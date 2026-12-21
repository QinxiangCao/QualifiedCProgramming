From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2014.P1941 Require Import flappy_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2014.P1941 Require Import flappy_c_program_spec.
Import flappy_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P1941.flappy_lib.
Local Open Scope sac_scope.

(*----- Function flappy_step -----*)

Definition flappy_step_safety_wit_1 :=
forall (lp: (@list Z)) (lc0: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z)  (PreH1 : (5 <= m)) (PreH2 : (m <= 1000)) (PreH3 : (1 <= up)) (PreH4 : (up < m)) (PreH5 : (1 <= down)) (PreH6 : (down < m)) (PreH7 : (0 <= low)) (PreH8 : (low < m)) (PreH9 : ((low + 1 ) < high)) (PreH10 : (high <= (m + 1 ))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc0 0)) /\ ((Znth q lc0 0) <= 1000000000)))),
  ((( &( "h" ) )) # Int  |->_)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flappy_step_safety_wit_2 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h <= m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : (0 <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < h)) -> ((Znth q lc 0) = 1000000000))),
  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition flappy_step_safety_wit_3 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h <= m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : (0 <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < h)) -> ((Znth q lc 0) = 1000000000))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_4 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h <= m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : (0 <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < h)) -> ((Znth q lc 0) = 1000000000))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_5 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : (0 <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < h)) -> ((Znth q lc 0) = 1000000000))),
  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_6 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h <= m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : (1 <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : ((Znth 0 lc 0) = 1000000000)) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  ((( &( "target" ) )) # Int  |->_)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ ((h + up ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + up )) ”
.

Definition flappy_step_safety_wit_7 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : ((h + up ) > m)) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : (1 <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 lc 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (((Znth h lp 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth h lp 0) + 1 )) ”
.

Definition flappy_step_safety_wit_8 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : ((h + up ) > m)) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : (1 <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 lc 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_9 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : ((h + up ) <= m)) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : (1 <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 lc 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (((Znth h lp 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth h lp 0) + 1 )) ”
.

Definition flappy_step_safety_wit_10 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : ((h + up ) <= m)) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : (1 <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 lc 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_11 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH2 : ((h + up ) > m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lp 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) ”
) \/
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH2 : ((h + up ) > m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lp 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) ”
).

Definition flappy_step_safety_wit_11_split_goal_1 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH2 : ((h + up ) > m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lp 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) <= INT_MAX) ”
.

Definition flappy_step_safety_wit_11_split_goal_2 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH2 : ((h + up ) > m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lp 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ ((INT_MIN) <= ((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) ”
.

Definition flappy_step_safety_wit_12 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH2 : ((h + up ) > m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lp 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_13 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH2 : ((h + up ) <= m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lp 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) ”
) \/
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH2 : ((h + up ) <= m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lp 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) ”
).

Definition flappy_step_safety_wit_13_split_goal_1 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH2 : ((h + up ) <= m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lp 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) <= INT_MAX) ”
.

Definition flappy_step_safety_wit_13_split_goal_2 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH2 : ((h + up ) <= m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lp 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ ((INT_MIN) <= ((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) ”
.

Definition flappy_step_safety_wit_14 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH2 : ((h + up ) <= m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lp 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_15 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH2 : ((h + up ) > m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lp 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (((Znth h lc 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth h lc 0) + 1 )) ”
.

Definition flappy_step_safety_wit_16 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH2 : ((h + up ) > m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lp 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_17 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH2 : ((h + up ) <= m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lp 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (((Znth h lc 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth h lc 0) + 1 )) ”
.

Definition flappy_step_safety_wit_18 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH2 : ((h + up ) <= m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lp 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_19 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH2 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH3 : ((h + up ) > m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_20 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH2 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH3 : ((h + up ) > m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_21 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH2 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH3 : ((h + up ) <= m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_22 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH2 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH3 : ((h + up ) <= m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_23 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lc 0) + 1 ) < (Znth m lc 0))) (PreH2 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH3 : ((h + up ) > m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lc 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lc 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_24 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lc 0) + 1 ) < (Znth m lc 0))) (PreH2 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH3 : ((h + up ) > m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lc 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lc 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_25 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lc 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH2 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH3 : ((h + up ) <= m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lc 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lc 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_26 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lc 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH2 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH3 : ((h + up ) <= m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lc 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lc 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_27 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) >= (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH2 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH3 : ((h + up ) > m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_28 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) >= (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH2 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH3 : ((h + up ) > m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_29 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) >= (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH2 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH3 : ((h + up ) <= m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_30 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) >= (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH2 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH3 : ((h + up ) <= m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_31 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lc 0) + 1 ) >= (Znth m lc 0))) (PreH2 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH3 : ((h + up ) > m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lc 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_32 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lc 0) + 1 ) >= (Znth m lc 0))) (PreH2 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH3 : ((h + up ) > m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lc 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> m)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_33 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lc 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH2 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH3 : ((h + up ) <= m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lc 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_34 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lc 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH2 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH3 : ((h + up ) <= m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> ((Znth h lc 0) + 1 ))
  **  ((( &( "target" ) )) # Int  |-> (h + up ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_35 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : (1 <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : ((Znth 0 lc 0) = 1000000000)) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ ((down + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (down + 1 )) ”
.

Definition flappy_step_safety_wit_36 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : (1 <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : ((Znth 0 lc 0) = 1000000000)) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_37 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h <= m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : ((down + 1 ) <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : ((Znth 0 lc 0) = 1000000000)) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  ((( &( "target" ) )) # Int  |->_)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ ((h - down ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h - down )) ”
.

Definition flappy_step_safety_wit_38 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : ((Znth h lp 0) < (Znth (h - down ) lc 0))) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : ((down + 1 ) <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 lc 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h - down )) ((Znth h lp 0)) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> (Znth h lp 0))
  **  ((( &( "target" ) )) # Int  |-> (h - down ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_39 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : ((Znth h lp 0) < (Znth (h - down ) lc 0))) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : ((down + 1 ) <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 lc 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h - down )) ((Znth h lp 0)) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> (Znth h lp 0))
  **  ((( &( "target" ) )) # Int  |-> (h - down ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_40 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : ((Znth h lp 0) >= (Znth (h - down ) lc 0))) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : ((down + 1 ) <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 lc 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> (Znth h lp 0))
  **  ((( &( "target" ) )) # Int  |-> (h - down ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_41 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : ((Znth h lp 0) >= (Znth (h - down ) lc 0))) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : ((down + 1 ) <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 lc 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "candidate" ) )) # Int  |-> (Znth h lp 0))
  **  ((( &( "target" ) )) # Int  |-> (h - down ))
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_42 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : ((down + 1 ) <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : ((Znth 0 lc 0) = 1000000000)) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition flappy_step_safety_wit_43 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : ((down + 1 ) <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : ((Znth 0 lc 0) = 1000000000)) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  ((( &( "answer" ) )) # Int  |-> 1000000000)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_44 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (h <= low)) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : (1 <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : (FlappyFilteredStep lp lc m up down low high h answer )),
  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition flappy_step_safety_wit_45 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (h >= high)) (PreH2 : (h > low)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : (FlappyFilteredStep lp lc m up down low high h answer )),
  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition flappy_step_safety_wit_46 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH2 : (h <= low)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "answer" ) )) # Int  |-> (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0))
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_47 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH2 : (h <= low)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "answer" ) )) # Int  |-> (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0))
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_48 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH2 : (h >= high)) (PreH3 : (h > low)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH21 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "answer" ) )) # Int  |-> (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0))
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_49 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH2 : (h >= high)) (PreH3 : (h > low)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH21 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "answer" ) )) # Int  |-> (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0))
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_50 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h lc 0) < answer)) (PreH2 : (h < high)) (PreH3 : (h > low)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH21 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) lc )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "answer" ) )) # Int  |-> (Znth h lc 0))
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_51 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h lc 0) < answer)) (PreH2 : (h < high)) (PreH3 : (h > low)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH21 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) lc )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "answer" ) )) # Int  |-> (Znth h lc 0))
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_52 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) >= answer)) (PreH2 : (h <= low)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_53 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) >= answer)) (PreH2 : (h <= low)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_54 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) >= answer)) (PreH2 : (h >= high)) (PreH3 : (h > low)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH21 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_55 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) >= answer)) (PreH2 : (h >= high)) (PreH3 : (h > low)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH21 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_safety_wit_56 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h lc 0) >= answer)) (PreH2 : (h < high)) (PreH3 : (h > low)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH21 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) lc )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_step_safety_wit_57 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h lc 0) >= answer)) (PreH2 : (h < high)) (PreH3 : (h > low)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH21 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) lc )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_step_entail_wit_1 :=
(
forall (lp: (@list Z)) (lc0: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z)  (PreH1 : (5 <= m)) (PreH2 : (m <= 1000)) (PreH3 : (1 <= up)) (PreH4 : (up < m)) (PreH5 : (1 <= down)) (PreH6 : (down < m)) (PreH7 : (0 <= low)) (PreH8 : (low < m)) (PreH9 : ((low + 1 ) < high)) (PreH10 : (high <= (m + 1 ))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc0 0)) /\ ((Znth q lc0 0) <= 1000000000)))),
  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc0 )
|--
  EX (lc: (@list Z))  (h: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (0 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < h)) -> ((Znth q lc 0) = 1000000000)) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
) \/
(
forall (lp: (@list Z)) (lc0: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z)  (PreH1 : (((@Zlength Z) (lc0)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc0 0)) /\ ((Znth q lc0 0) <= 1000000000)))),
  TT && emp 
|--
  “ forall (q : Z), (((0 <= q) /\ (q < 0)) -> ((Znth q lc0 0) = 1000000000)) ”
  &&  emp
).

Definition flappy_step_entail_wit_1_split_goal_1 :=
forall (lp: (@list Z)) (lc0: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z)  (PreH1 : (((@Zlength Z) (lc0)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc0 0)) /\ ((Znth q lc0 0) <= 1000000000)))),
  forall (q : Z), (((0 <= q) /\ (q < 0)) -> ((Znth q lc0 0) = 1000000000))
.

Definition flappy_step_entail_wit_2 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h <= m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : (0 <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < h)) -> ((Znth q lc 0) = 1000000000))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
  **  (IntArray.full prev (m + 1 ) lp )
|--
  EX (lc_2: (@list Z))  (h_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (0 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < h_2)) -> ((Znth q lc_2 0) = 1000000000)) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (0 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < h)) -> ((Znth q lc 0) = 1000000000))),
  TT && emp 
|--
  “ forall (q : Z), (((0 <= q) /\ (q < (h + 1 ))) -> ((Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0) = 1000000000)) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0) <= 1000000000))) ”
  &&  emp
).

Definition flappy_step_entail_wit_2_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (0 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < h)) -> ((Znth q lc 0) = 1000000000))),
  forall (q : Z), (((0 <= q) /\ (q < (h + 1 ))) -> ((Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0) = 1000000000))
.

Definition flappy_step_entail_wit_2_split_goal_2 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (0 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < h)) -> ((Znth q lc 0) = 1000000000))),
  forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0) <= 1000000000)))
.

Definition flappy_step_entail_wit_3 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : (0 <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < h)) -> ((Znth q lc 0) = 1000000000))),
  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> 1)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  EX (lc_2: (@list Z))  (h_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ ((Znth 0 lc_2 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h_2 q (Znth q lc_2 0) )) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH3 : (h > m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (0 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < h)) -> ((Znth q lc 0) = 1000000000))),
  TT && emp 
|--
  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up 1 q (Znth q lc 0) )) ”
  &&  emp
).

Definition flappy_step_entail_wit_3_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH3 : (h > m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (0 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < h)) -> ((Znth q lc 0) = 1000000000))),
  forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up 1 q (Znth q lc 0) ))
.

Definition flappy_step_entail_wit_4_1 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH2 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH3 : ((h + up ) > m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
|--
  EX (lc_2: (@list Z))  (h_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ ((Znth 0 lc_2 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h_2 q (Znth q lc_2 0) )) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (m) (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH5 : ((h + up ) > m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  TT && emp 
|--
  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q ((@replace_Znth Z) (m) (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))) 0) )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (m) (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))) 0)) /\ ((Znth q ((@replace_Znth Z) (m) (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))) 0) <= 1000000000))) ”
  &&  “ ((Znth 0 ((@replace_Znth Z) (m) (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))) 0) = 1000000000) ”
  &&  emp
).

Definition flappy_step_entail_wit_4_1_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (m) (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH5 : ((h + up ) > m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q ((@replace_Znth Z) (m) (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))) 0) ))
.

Definition flappy_step_entail_wit_4_1_split_goal_2 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (m) (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH5 : ((h + up ) > m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (m) (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))) 0)) /\ ((Znth q ((@replace_Znth Z) (m) (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))) 0) <= 1000000000)))
.

Definition flappy_step_entail_wit_4_1_split_goal_3 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (m) (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH5 : ((h + up ) > m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  ((Znth 0 ((@replace_Znth Z) (m) (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))) 0) = 1000000000)
.

Definition flappy_step_entail_wit_4_2 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH2 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH3 : ((h + up ) <= m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
|--
  EX (lc_2: (@list Z))  (h_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ ((Znth 0 lc_2 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h_2 q (Znth q lc_2 0) )) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h + up )) (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH5 : ((h + up ) <= m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  TT && emp 
|--
  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q ((@replace_Znth Z) ((h + up )) (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))) 0) )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) ((h + up )) (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))) 0)) /\ ((Znth q ((@replace_Znth Z) ((h + up )) (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))) 0) <= 1000000000))) ”
  &&  “ ((Znth 0 ((@replace_Znth Z) ((h + up )) (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))) 0) = 1000000000) ”
  &&  emp
).

Definition flappy_step_entail_wit_4_2_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h + up )) (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH5 : ((h + up ) <= m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q ((@replace_Znth Z) ((h + up )) (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))) 0) ))
.

Definition flappy_step_entail_wit_4_2_split_goal_2 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h + up )) (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH5 : ((h + up ) <= m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) ((h + up )) (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))) 0)) /\ ((Znth q ((@replace_Znth Z) ((h + up )) (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))) 0) <= 1000000000)))
.

Definition flappy_step_entail_wit_4_2_split_goal_3 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h + up )) (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH5 : ((h + up ) <= m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  ((Znth 0 ((@replace_Znth Z) ((h + up )) (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 )) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))) 0) = 1000000000)
.

Definition flappy_step_entail_wit_4_3 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lc 0) + 1 ) < (Znth m lc 0))) (PreH2 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH3 : ((h + up ) > m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lc 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
|--
  EX (lc_2: (@list Z))  (h_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ ((Znth 0 lc_2 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h_2 q (Znth q lc_2 0) )) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (m) (((Znth h lc 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h lc 0) + 1 ) < (Znth m lc 0))) (PreH4 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH5 : ((h + up ) > m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  TT && emp 
|--
  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q ((@replace_Znth Z) (m) (((Znth h lc 0) + 1 )) (lc)) 0) )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (m) (((Znth h lc 0) + 1 )) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) (m) (((Znth h lc 0) + 1 )) (lc)) 0) <= 1000000000))) ”
  &&  “ ((Znth 0 ((@replace_Znth Z) (m) (((Znth h lc 0) + 1 )) (lc)) 0) = 1000000000) ”
  &&  emp
).

Definition flappy_step_entail_wit_4_3_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (m) (((Znth h lc 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h lc 0) + 1 ) < (Znth m lc 0))) (PreH4 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH5 : ((h + up ) > m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q ((@replace_Znth Z) (m) (((Znth h lc 0) + 1 )) (lc)) 0) ))
.

Definition flappy_step_entail_wit_4_3_split_goal_2 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (m) (((Znth h lc 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h lc 0) + 1 ) < (Znth m lc 0))) (PreH4 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH5 : ((h + up ) > m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (m) (((Znth h lc 0) + 1 )) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) (m) (((Znth h lc 0) + 1 )) (lc)) 0) <= 1000000000)))
.

Definition flappy_step_entail_wit_4_3_split_goal_3 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (m) (((Znth h lc 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h lc 0) + 1 ) < (Znth m lc 0))) (PreH4 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH5 : ((h + up ) > m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  ((Znth 0 ((@replace_Znth Z) (m) (((Znth h lc 0) + 1 )) (lc)) 0) = 1000000000)
.

Definition flappy_step_entail_wit_4_4 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lc 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH2 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH3 : ((h + up ) <= m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lc 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
|--
  EX (lc_2: (@list Z))  (h_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ ((Znth 0 lc_2 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h_2 q (Znth q lc_2 0) )) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h + up )) (((Znth h lc 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h lc 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH4 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH5 : ((h + up ) <= m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  TT && emp 
|--
  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q ((@replace_Znth Z) ((h + up )) (((Znth h lc 0) + 1 )) (lc)) 0) )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) ((h + up )) (((Znth h lc 0) + 1 )) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) ((h + up )) (((Znth h lc 0) + 1 )) (lc)) 0) <= 1000000000))) ”
  &&  “ ((Znth 0 ((@replace_Znth Z) ((h + up )) (((Znth h lc 0) + 1 )) (lc)) 0) = 1000000000) ”
  &&  emp
).

Definition flappy_step_entail_wit_4_4_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h + up )) (((Znth h lc 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h lc 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH4 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH5 : ((h + up ) <= m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q ((@replace_Znth Z) ((h + up )) (((Znth h lc 0) + 1 )) (lc)) 0) ))
.

Definition flappy_step_entail_wit_4_4_split_goal_2 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h + up )) (((Znth h lc 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h lc 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH4 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH5 : ((h + up ) <= m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) ((h + up )) (((Znth h lc 0) + 1 )) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) ((h + up )) (((Znth h lc 0) + 1 )) (lc)) 0) <= 1000000000)))
.

Definition flappy_step_entail_wit_4_4_split_goal_3 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h + up )) (((Znth h lc 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h lc 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH4 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH5 : ((h + up ) <= m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  ((Znth 0 ((@replace_Znth Z) ((h + up )) (((Znth h lc 0) + 1 )) (lc)) 0) = 1000000000)
.

Definition flappy_step_entail_wit_4_5 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) >= (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH2 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH3 : ((h + up ) > m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
|--
  EX (lc_2: (@list Z))  (h_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ ((Znth 0 lc_2 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h_2 q (Znth q lc_2 0) )) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) >= (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH5 : ((h + up ) > m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  TT && emp 
|--
  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) <= 1000000000))) ”
  &&  “ ((Znth 0 ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) = 1000000000) ”
  &&  emp
).

Definition flappy_step_entail_wit_4_5_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) >= (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH5 : ((h + up ) > m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) ))
.

Definition flappy_step_entail_wit_4_5_split_goal_2 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) >= (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH5 : ((h + up ) > m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) <= 1000000000)))
.

Definition flappy_step_entail_wit_4_5_split_goal_3 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) >= (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH5 : ((h + up ) > m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  ((Znth 0 ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) = 1000000000)
.

Definition flappy_step_entail_wit_4_6 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) >= (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH2 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH3 : ((h + up ) <= m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
|--
  EX (lc_2: (@list Z))  (h_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ ((Znth 0 lc_2 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h_2 q (Znth q lc_2 0) )) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) >= (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH5 : ((h + up ) <= m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  TT && emp 
|--
  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) <= 1000000000))) ”
  &&  “ ((Znth 0 ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) = 1000000000) ”
  &&  emp
).

Definition flappy_step_entail_wit_4_6_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) >= (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH5 : ((h + up ) <= m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) ))
.

Definition flappy_step_entail_wit_4_6_split_goal_2 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) >= (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH5 : ((h + up ) <= m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) <= 1000000000)))
.

Definition flappy_step_entail_wit_4_6_split_goal_3 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)))) = (m + 1 ))) (PreH3 : (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) >= (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH4 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH5 : ((h + up ) <= m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  ((Znth 0 ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) = 1000000000)
.

Definition flappy_step_entail_wit_4_7 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lc 0) + 1 ) >= (Znth m lc 0))) (PreH2 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH3 : ((h + up ) > m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
|--
  EX (lc_2: (@list Z))  (h_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ ((Znth 0 lc_2 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h_2 q (Znth q lc_2 0) )) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH3 : (((Znth h lc 0) + 1 ) >= (Znth m lc 0))) (PreH4 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH5 : ((h + up ) > m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  TT && emp 
|--
  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q lc 0) )) ”
  &&  emp
).

Definition flappy_step_entail_wit_4_7_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH3 : (((Znth h lc 0) + 1 ) >= (Znth m lc 0))) (PreH4 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH5 : ((h + up ) > m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q lc 0) ))
.

Definition flappy_step_entail_wit_4_8 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lc 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH2 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH3 : ((h + up ) <= m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
|--
  EX (lc_2: (@list Z))  (h_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ ((Znth 0 lc_2 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h_2 q (Znth q lc_2 0) )) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH3 : (((Znth h lc 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH4 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH5 : ((h + up ) <= m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  TT && emp 
|--
  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q lc 0) )) ”
  &&  emp
).

Definition flappy_step_entail_wit_4_8_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH3 : (((Znth h lc 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH4 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH5 : ((h + up ) <= m)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : ((Znth 0 lc 0) = 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up (h + 1 ) q (Znth q lc 0) ))
.

Definition flappy_step_entail_wit_5 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : (1 <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : ((Znth 0 lc 0) = 1000000000)) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (down + 1 ))
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  EX (lc_2: (@list Z))  (h_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ ((down + 1 ) <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ ((Znth 0 lc_2 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h_2 q (Znth q lc_2 0) )) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH3 : (h > m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  TT && emp 
|--
  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down (down + 1 ) q (Znth q lc 0) )) ”
  &&  emp
).

Definition flappy_step_entail_wit_5_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH3 : (h > m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down (down + 1 ) q (Znth q lc 0) ))
.

Definition flappy_step_entail_wit_6_1 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : ((Znth h lp 0) < (Znth (h - down ) lc 0))) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : ((down + 1 ) <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 lc 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h - down )) ((Znth h lp 0)) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
|--
  EX (lc_2: (@list Z))  (h_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ ((down + 1 ) <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ ((Znth 0 lc_2 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h_2 q (Znth q lc_2 0) )) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h - down )) ((Znth h lp 0)) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h lp 0) < (Znth (h - down ) lc 0))) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : ((down + 1 ) <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  TT && emp 
|--
  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down (h + 1 ) q (Znth q ((@replace_Znth Z) ((h - down )) ((Znth h lp 0)) (lc)) 0) )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) ((h - down )) ((Znth h lp 0)) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) ((h - down )) ((Znth h lp 0)) (lc)) 0) <= 1000000000))) ”
  &&  “ ((Znth 0 ((@replace_Znth Z) ((h - down )) ((Znth h lp 0)) (lc)) 0) = 1000000000) ”
  &&  emp
).

Definition flappy_step_entail_wit_6_1_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h - down )) ((Znth h lp 0)) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h lp 0) < (Znth (h - down ) lc 0))) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : ((down + 1 ) <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down (h + 1 ) q (Znth q ((@replace_Znth Z) ((h - down )) ((Znth h lp 0)) (lc)) 0) ))
.

Definition flappy_step_entail_wit_6_1_split_goal_2 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h - down )) ((Znth h lp 0)) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h lp 0) < (Znth (h - down ) lc 0))) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : ((down + 1 ) <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) ((h - down )) ((Znth h lp 0)) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) ((h - down )) ((Znth h lp 0)) (lc)) 0) <= 1000000000)))
.

Definition flappy_step_entail_wit_6_1_split_goal_3 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) ((h - down )) ((Znth h lp 0)) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h lp 0) < (Znth (h - down ) lc 0))) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : ((down + 1 ) <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  ((Znth 0 ((@replace_Znth Z) ((h - down )) ((Znth h lp 0)) (lc)) 0) = 1000000000)
.

Definition flappy_step_entail_wit_6_2 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : ((Znth h lp 0) >= (Znth (h - down ) lc 0))) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : ((down + 1 ) <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 lc 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
|--
  EX (lc_2: (@list Z))  (h_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ ((down + 1 ) <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ ((Znth 0 lc_2 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h_2 q (Znth q lc_2 0) )) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH3 : ((Znth h lp 0) >= (Znth (h - down ) lc 0))) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : ((down + 1 ) <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  TT && emp 
|--
  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down (h + 1 ) q (Znth q lc 0) )) ”
  &&  emp
).

Definition flappy_step_entail_wit_6_2_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH3 : ((Znth h lp 0) >= (Znth (h - down ) lc 0))) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : ((down + 1 ) <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down (h + 1 ) q (Znth q lc 0) ))
.

Definition flappy_step_entail_wit_7 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : ((down + 1 ) <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : ((Znth 0 lc 0) = 1000000000)) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  ((( &( "answer" ) )) # Int  |-> 1000000000)
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> 1)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  EX (lc_2: (@list Z))  (h_2: Z)  (answer: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ (FlappyFilteredStep lp lc_2 m up down low high h_2 answer ) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH3 : (h > m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : ((down + 1 ) <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  TT && emp 
|--
  “ (FlappyFilteredStep lp lc m up down low high 1 1000000000 ) ”
  &&  emp
).

Definition flappy_step_entail_wit_7_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH3 : (h > m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : ((down + 1 ) <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  (FlappyFilteredStep lp lc m up down low high 1 1000000000 )
.

Definition flappy_step_entail_wit_8_1 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH2 : (h <= low)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
  **  ((( &( "answer" ) )) # Int  |-> (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0))
  **  (IntArray.full prev (m + 1 ) lp )
|--
  EX (lc_2: (@list Z))  (h_2: Z)  (answer_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ (FlappyFilteredStep lp lc_2 m up down low high h_2 answer_2 ) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH4 : (h <= low)) (PreH5 : (h <= m)) (PreH6 : (5 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (1 <= up)) (PreH9 : (up < m)) (PreH10 : (1 <= down)) (PreH11 : (down < m)) (PreH12 : (0 <= low)) (PreH13 : (low < m)) (PreH14 : ((low + 1 ) < high)) (PreH15 : (high <= (m + 1 ))) (PreH16 : (1 <= h)) (PreH17 : (h <= (m + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : (FlappyFilteredStep lp lc m up down low high h answer )),
  TT && emp 
|--
  “ (FlappyFilteredStep lp ((@replace_Znth Z) (h) (1000000000) (lc)) m up down low high (h + 1 ) (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0) <= 1000000000))) ”
  &&  “ (0 <= (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0)) ”
  &&  emp
).

Definition flappy_step_entail_wit_8_1_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH4 : (h <= low)) (PreH5 : (h <= m)) (PreH6 : (5 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (1 <= up)) (PreH9 : (up < m)) (PreH10 : (1 <= down)) (PreH11 : (down < m)) (PreH12 : (0 <= low)) (PreH13 : (low < m)) (PreH14 : ((low + 1 ) < high)) (PreH15 : (high <= (m + 1 ))) (PreH16 : (1 <= h)) (PreH17 : (h <= (m + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (FlappyFilteredStep lp ((@replace_Znth Z) (h) (1000000000) (lc)) m up down low high (h + 1 ) (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) )
.

Definition flappy_step_entail_wit_8_1_split_goal_2 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH4 : (h <= low)) (PreH5 : (h <= m)) (PreH6 : (5 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (1 <= up)) (PreH9 : (up < m)) (PreH10 : (1 <= down)) (PreH11 : (down < m)) (PreH12 : (0 <= low)) (PreH13 : (low < m)) (PreH14 : ((low + 1 ) < high)) (PreH15 : (high <= (m + 1 ))) (PreH16 : (1 <= h)) (PreH17 : (h <= (m + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : (FlappyFilteredStep lp lc m up down low high h answer )),
  forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0) <= 1000000000)))
.

Definition flappy_step_entail_wit_8_1_split_goal_3 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH4 : (h <= low)) (PreH5 : (h <= m)) (PreH6 : (5 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (1 <= up)) (PreH9 : (up < m)) (PreH10 : (1 <= down)) (PreH11 : (down < m)) (PreH12 : (0 <= low)) (PreH13 : (low < m)) (PreH14 : ((low + 1 ) < high)) (PreH15 : (high <= (m + 1 ))) (PreH16 : (1 <= h)) (PreH17 : (h <= (m + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (0 <= (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0))
.

Definition flappy_step_entail_wit_8_2 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH2 : (h >= high)) (PreH3 : (h > low)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH21 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
  **  ((( &( "answer" ) )) # Int  |-> (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0))
  **  (IntArray.full prev (m + 1 ) lp )
|--
  EX (lc_2: (@list Z))  (h_2: Z)  (answer_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ (FlappyFilteredStep lp lc_2 m up down low high h_2 answer_2 ) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH4 : (h >= high)) (PreH5 : (h > low)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000000)) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH23 : (FlappyFilteredStep lp lc m up down low high h answer )),
  TT && emp 
|--
  “ (FlappyFilteredStep lp ((@replace_Znth Z) (h) (1000000000) (lc)) m up down low high (h + 1 ) (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0) <= 1000000000))) ”
  &&  “ (0 <= (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0)) ”
  &&  emp
).

Definition flappy_step_entail_wit_8_2_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH4 : (h >= high)) (PreH5 : (h > low)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000000)) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH23 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (FlappyFilteredStep lp ((@replace_Znth Z) (h) (1000000000) (lc)) m up down low high (h + 1 ) (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) )
.

Definition flappy_step_entail_wit_8_2_split_goal_2 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH4 : (h >= high)) (PreH5 : (h > low)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000000)) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH23 : (FlappyFilteredStep lp lc m up down low high h answer )),
  forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0) <= 1000000000)))
.

Definition flappy_step_entail_wit_8_2_split_goal_3 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH4 : (h >= high)) (PreH5 : (h > low)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000000)) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH23 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (0 <= (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0))
.

Definition flappy_step_entail_wit_8_3 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h lc 0) < answer)) (PreH2 : (h < high)) (PreH3 : (h > low)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH21 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) lc )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
  **  ((( &( "answer" ) )) # Int  |-> (Znth h lc 0))
  **  (IntArray.full prev (m + 1 ) lp )
|--
  EX (lc_2: (@list Z))  (h_2: Z)  (answer_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ (FlappyFilteredStep lp lc_2 m up down low high h_2 answer_2 ) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH3 : ((Znth h lc 0) < answer)) (PreH4 : (h < high)) (PreH5 : (h > low)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000000)) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH23 : (FlappyFilteredStep lp lc m up down low high h answer )),
  TT && emp 
|--
  “ (FlappyFilteredStep lp lc m up down low high (h + 1 ) (Znth h lc 0) ) ”
  &&  emp
).

Definition flappy_step_entail_wit_8_3_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH3 : ((Znth h lc 0) < answer)) (PreH4 : (h < high)) (PreH5 : (h > low)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000000)) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH23 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (FlappyFilteredStep lp lc m up down low high (h + 1 ) (Znth h lc 0) )
.

Definition flappy_step_entail_wit_8_4 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) >= answer)) (PreH2 : (h <= low)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full prev (m + 1 ) lp )
|--
  EX (lc_2: (@list Z))  (h_2: Z)  (answer_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ (FlappyFilteredStep lp lc_2 m up down low high h_2 answer_2 ) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) >= answer)) (PreH4 : (h <= low)) (PreH5 : (h <= m)) (PreH6 : (5 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (1 <= up)) (PreH9 : (up < m)) (PreH10 : (1 <= down)) (PreH11 : (down < m)) (PreH12 : (0 <= low)) (PreH13 : (low < m)) (PreH14 : ((low + 1 ) < high)) (PreH15 : (high <= (m + 1 ))) (PreH16 : (1 <= h)) (PreH17 : (h <= (m + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : (FlappyFilteredStep lp lc m up down low high h answer )),
  TT && emp 
|--
  “ (FlappyFilteredStep lp ((@replace_Znth Z) (h) (1000000000) (lc)) m up down low high (h + 1 ) answer ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0) <= 1000000000))) ”
  &&  emp
).

Definition flappy_step_entail_wit_8_4_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) >= answer)) (PreH4 : (h <= low)) (PreH5 : (h <= m)) (PreH6 : (5 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (1 <= up)) (PreH9 : (up < m)) (PreH10 : (1 <= down)) (PreH11 : (down < m)) (PreH12 : (0 <= low)) (PreH13 : (low < m)) (PreH14 : ((low + 1 ) < high)) (PreH15 : (high <= (m + 1 ))) (PreH16 : (1 <= h)) (PreH17 : (h <= (m + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (FlappyFilteredStep lp ((@replace_Znth Z) (h) (1000000000) (lc)) m up down low high (h + 1 ) answer )
.

Definition flappy_step_entail_wit_8_4_split_goal_2 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) >= answer)) (PreH4 : (h <= low)) (PreH5 : (h <= m)) (PreH6 : (5 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (1 <= up)) (PreH9 : (up < m)) (PreH10 : (1 <= down)) (PreH11 : (down < m)) (PreH12 : (0 <= low)) (PreH13 : (low < m)) (PreH14 : ((low + 1 ) < high)) (PreH15 : (high <= (m + 1 ))) (PreH16 : (1 <= h)) (PreH17 : (h <= (m + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= 1000000000)) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH22 : (FlappyFilteredStep lp lc m up down low high h answer )),
  forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0) <= 1000000000)))
.

Definition flappy_step_entail_wit_8_5 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) >= answer)) (PreH2 : (h >= high)) (PreH3 : (h > low)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH21 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full prev (m + 1 ) lp )
|--
  EX (lc_2: (@list Z))  (h_2: Z)  (answer_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ (FlappyFilteredStep lp lc_2 m up down low high h_2 answer_2 ) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) >= answer)) (PreH4 : (h >= high)) (PreH5 : (h > low)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000000)) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH23 : (FlappyFilteredStep lp lc m up down low high h answer )),
  TT && emp 
|--
  “ (FlappyFilteredStep lp ((@replace_Znth Z) (h) (1000000000) (lc)) m up down low high (h + 1 ) answer ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0) <= 1000000000))) ”
  &&  emp
).

Definition flappy_step_entail_wit_8_5_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) >= answer)) (PreH4 : (h >= high)) (PreH5 : (h > low)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000000)) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH23 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (FlappyFilteredStep lp ((@replace_Znth Z) (h) (1000000000) (lc)) m up down low high (h + 1 ) answer )
.

Definition flappy_step_entail_wit_8_5_split_goal_2 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (h) (1000000000) (lc)))) = (m + 1 ))) (PreH3 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) >= answer)) (PreH4 : (h >= high)) (PreH5 : (h > low)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000000)) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH23 : (FlappyFilteredStep lp lc m up down low high h answer )),
  forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0)) /\ ((Znth q ((@replace_Znth Z) (h) (1000000000) (lc)) 0) <= 1000000000)))
.

Definition flappy_step_entail_wit_8_6 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h lc 0) >= answer)) (PreH2 : (h < high)) (PreH3 : (h > low)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH21 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) lc )
  **  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full prev (m + 1 ) lp )
|--
  EX (lc_2: (@list Z))  (h_2: Z)  (answer_2: Z) ,
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  “ (FlappyFilteredStep lp lc_2 m up down low high h_2 answer_2 ) ”
  &&  ((( &( "prev" ) )) # Ptr  |-> prev)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "up" ) )) # Int  |-> up)
  **  ((( &( "down" ) )) # Int  |-> down)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH3 : ((Znth h lc 0) >= answer)) (PreH4 : (h < high)) (PreH5 : (h > low)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000000)) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH23 : (FlappyFilteredStep lp lc m up down low high h answer )),
  TT && emp 
|--
  “ (FlappyFilteredStep lp lc m up down low high (h + 1 ) answer ) ”
  &&  emp
).

Definition flappy_step_entail_wit_8_6_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (lp)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (lc)) = (m + 1 ))) (PreH3 : ((Znth h lc 0) >= answer)) (PreH4 : (h < high)) (PreH5 : (h > low)) (PreH6 : (h <= m)) (PreH7 : (5 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (1 <= up)) (PreH10 : (up < m)) (PreH11 : (1 <= down)) (PreH12 : (down < m)) (PreH13 : (0 <= low)) (PreH14 : (low < m)) (PreH15 : ((low + 1 ) < high)) (PreH16 : (high <= (m + 1 ))) (PreH17 : (1 <= h)) (PreH18 : (h <= (m + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000000)) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH23 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (FlappyFilteredStep lp lc m up down low high (h + 1 ) answer )
.

Definition flappy_step_return_wit_1 :=
(
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : (1 <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  EX (lc_2: (@list Z)) ,
  “ (0 <= answer) ”
  &&  “ (answer <= 1000000000) ”
  &&  “ (FlappyFilteredStep lp lc_2 m up down low high (m + 1 ) answer ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc_2 0)) /\ ((Znth q lc_2 0) <= 1000000000))) ”
  &&  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc_2 )
) \/
(
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : (1 <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : (FlappyFilteredStep lp lc m up down low high h answer )),
  TT && emp 
|--
  “ (FlappyFilteredStep lp lc m up down low high (m + 1 ) answer ) ”
  &&  emp
).

Definition flappy_step_return_wit_1_split_goal_1 :=
forall (lp: (@list Z)) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : (1 <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (FlappyFilteredStep lp lc m up down low high (m + 1 ) answer )
.

Definition flappy_step_partial_solve_wit_1 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h <= m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : (0 <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < h)) -> ((Znth q lc 0) = 1000000000))),
  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (0 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < h)) -> ((Znth q lc 0) = 1000000000)) ”
  &&  (((cur + (h * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i cur h 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_2 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : ((h + up ) > m)) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : (1 <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 lc 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ ((h + up ) > m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((prev + (h * sizeof(INT)))) # Int  |-> (Znth h lp 0))
  **  (IntArray.missing_i prev h 0 (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
.

Definition flappy_step_partial_solve_wit_3 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : ((h + up ) <= m)) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : (1 <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 lc 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ ((h + up ) <= m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((prev + (h * sizeof(INT)))) # Int  |-> (Znth h lp 0))
  **  (IntArray.missing_i prev h 0 (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
.

Definition flappy_step_partial_solve_wit_4 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : ((h + up ) > m)) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : (1 <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 lc 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ ((h + up ) > m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + (m * sizeof(INT)))) # Int  |-> (Znth m lc 0))
  **  (IntArray.missing_i cur m 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_5 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : ((h + up ) <= m)) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : (1 <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 lc 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ ((h + up ) <= m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + ((h + up ) * sizeof(INT)))) # Int  |-> (Znth (h + up ) lc 0))
  **  (IntArray.missing_i cur (h + up ) 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_6 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH2 : ((h + up ) > m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (((Znth h lp 0) + 1 ) < (Znth m lc 0)) ”
  &&  “ ((h + up ) > m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + (m * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i cur m 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_7 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH2 : ((h + up ) <= m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0)) ”
  &&  “ ((h + up ) <= m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + ((h + up ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i cur (h + up ) 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_8 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH2 : ((h + up ) > m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (((Znth h lp 0) + 1 ) < (Znth m lc 0)) ”
  &&  “ ((h + up ) > m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + (h * sizeof(INT)))) # Int  |-> (Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))
  **  (IntArray.missing_i cur h 0 (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_9 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH2 : ((h + up ) <= m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0)) ”
  &&  “ ((h + up ) <= m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + (h * sizeof(INT)))) # Int  |-> (Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))
  **  (IntArray.missing_i cur h 0 (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_10 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH2 : ((h + up ) > m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (((Znth h lp 0) + 1 ) >= (Znth m lc 0)) ”
  &&  “ ((h + up ) > m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + (h * sizeof(INT)))) # Int  |-> (Znth h lc 0))
  **  (IntArray.missing_i cur h 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_11 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH2 : ((h + up ) <= m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0)) ”
  &&  “ ((h + up ) <= m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + (h * sizeof(INT)))) # Int  |-> (Znth h lc 0))
  **  (IntArray.missing_i cur h 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_12 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH2 : ((h + up ) > m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (((Znth h lp 0) + 1 ) < (Znth m lc 0)) ”
  &&  “ ((h + up ) > m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + (m * sizeof(INT)))) # Int  |-> (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))
  **  (IntArray.missing_i cur m 0 (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_13 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH2 : ((h + up ) <= m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0)) ”
  &&  “ ((h + up ) <= m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + ((h + up ) * sizeof(INT)))) # Int  |-> (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))
  **  (IntArray.missing_i cur (h + up ) 0 (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_14 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH2 : ((h + up ) > m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (((Znth h lp 0) + 1 ) >= (Znth m lc 0)) ”
  &&  “ ((h + up ) > m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + (m * sizeof(INT)))) # Int  |-> (Znth m lc 0))
  **  (IntArray.missing_i cur m 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_15 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH2 : ((h + up ) <= m)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : ((Znth 0 lc 0) = 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0)) ”
  &&  “ ((h + up ) <= m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + ((h + up ) * sizeof(INT)))) # Int  |-> (Znth (h + up ) lc 0))
  **  (IntArray.missing_i cur (h + up ) 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_16 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH2 : (((Znth h lp 0) + 1 ) < (Znth m lc 0))) (PreH3 : ((h + up ) > m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (((Znth h ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth m ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) 0)) ”
  &&  “ (((Znth h lp 0) + 1 ) < (Znth m lc 0)) ”
  &&  “ ((h + up ) > m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + (m * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i cur m 0 (m + 1 ) ((@replace_Znth Z) (m) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_17 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0))) (PreH2 : (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH3 : ((h + up ) <= m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (((Znth h ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0) + 1 ) < (Znth (h + up ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) 0)) ”
  &&  “ (((Znth h lp 0) + 1 ) < (Znth (h + up ) lc 0)) ”
  &&  “ ((h + up ) <= m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + ((h + up ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i cur (h + up ) 0 (m + 1 ) ((@replace_Znth Z) ((h + up )) (((Znth h lp 0) + 1 )) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_18 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lc 0) + 1 ) < (Znth m lc 0))) (PreH2 : (((Znth h lp 0) + 1 ) >= (Znth m lc 0))) (PreH3 : ((h + up ) > m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (((Znth h lc 0) + 1 ) < (Znth m lc 0)) ”
  &&  “ (((Znth h lp 0) + 1 ) >= (Znth m lc 0)) ”
  &&  “ ((h + up ) > m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + (m * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i cur m 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_19 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (((Znth h lc 0) + 1 ) < (Znth (h + up ) lc 0))) (PreH2 : (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0))) (PreH3 : ((h + up ) <= m)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : ((Znth 0 lc 0) = 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (((Znth h lc 0) + 1 ) < (Znth (h + up ) lc 0)) ”
  &&  “ (((Znth h lp 0) + 1 ) >= (Znth (h + up ) lc 0)) ”
  &&  “ ((h + up ) <= m) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyFlapMinimum lp m up h q (Znth q lc 0) )) ”
  &&  (((cur + ((h + up ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i cur (h + up ) 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_20 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h <= m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : ((down + 1 ) <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : ((Znth 0 lc 0) = 1000000000)) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ ((down + 1 ) <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) )) ”
  &&  (((prev + (h * sizeof(INT)))) # Int  |-> (Znth h lp 0))
  **  (IntArray.missing_i prev h 0 (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
.

Definition flappy_step_partial_solve_wit_21 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : (h <= m)) (PreH2 : (5 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (1 <= up)) (PreH5 : (up < m)) (PreH6 : (1 <= down)) (PreH7 : (down < m)) (PreH8 : (0 <= low)) (PreH9 : (low < m)) (PreH10 : ((low + 1 ) < high)) (PreH11 : (high <= (m + 1 ))) (PreH12 : ((down + 1 ) <= h)) (PreH13 : (h <= (m + 1 ))) (PreH14 : ((Znth 0 lc 0) = 1000000000)) (PreH15 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ ((down + 1 ) <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) )) ”
  &&  (((cur + ((h - down ) * sizeof(INT)))) # Int  |-> (Znth (h - down ) lc 0))
  **  (IntArray.missing_i cur (h - down ) 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_22 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z)  (PreH1 : ((Znth h lp 0) < (Znth (h - down ) lc 0))) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : ((down + 1 ) <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 lc 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) ))),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ ((Znth h lp 0) < (Znth (h - down ) lc 0)) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ ((down + 1 ) <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 lc 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q <= m)) -> (FlappyMoveMinimum lp m up down h q (Znth q lc 0) )) ”
  &&  (((cur + ((h - down ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i cur (h - down ) 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_23 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (h <= low)) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : (1 <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (h <= low) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ (FlappyFilteredStep lp lc m up down low high h answer ) ”
  &&  (((cur + (h * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i cur h 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_24 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (h >= high)) (PreH2 : (h > low)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (h >= high) ”
  &&  “ (h > low) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ (FlappyFilteredStep lp lc m up down low high h answer ) ”
  &&  (((cur + (h * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i cur h 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_25 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (h <= low)) (PreH2 : (h <= m)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (1 <= up)) (PreH6 : (up < m)) (PreH7 : (1 <= down)) (PreH8 : (down < m)) (PreH9 : (0 <= low)) (PreH10 : (low < m)) (PreH11 : ((low + 1 ) < high)) (PreH12 : (high <= (m + 1 ))) (PreH13 : (1 <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH19 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (h <= low) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ (FlappyFilteredStep lp lc m up down low high h answer ) ”
  &&  (((cur + (h * sizeof(INT)))) # Int  |-> (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0))
  **  (IntArray.missing_i cur h 0 (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_26 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (h >= high)) (PreH2 : (h > low)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ (h >= high) ”
  &&  “ (h > low) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ (FlappyFilteredStep lp lc m up down low high h answer ) ”
  &&  (((cur + (h * sizeof(INT)))) # Int  |-> (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0))
  **  (IntArray.missing_i cur h 0 (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_27 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : (h < high)) (PreH2 : (h > low)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full prev (m + 1 ) lp )
  **  (IntArray.full cur (m + 1 ) lc )
|--
  “ (h < high) ”
  &&  “ (h > low) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ (FlappyFilteredStep lp lc m up down low high h answer ) ”
  &&  (((cur + (h * sizeof(INT)))) # Int  |-> (Znth h lc 0))
  **  (IntArray.missing_i cur h 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_28 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH2 : (h <= low)) (PreH3 : (h <= m)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (1 <= up)) (PreH7 : (up < m)) (PreH8 : (1 <= down)) (PreH9 : (down < m)) (PreH10 : (0 <= low)) (PreH11 : (low < m)) (PreH12 : ((low + 1 ) < high)) (PreH13 : (high <= (m + 1 ))) (PreH14 : (1 <= h)) (PreH15 : (h <= (m + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH20 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer) ”
  &&  “ (h <= low) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ (FlappyFilteredStep lp lc m up down low high h answer ) ”
  &&  (((cur + (h * sizeof(INT)))) # Int  |-> (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0))
  **  (IntArray.missing_i cur h 0 (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_29 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer)) (PreH2 : (h >= high)) (PreH3 : (h > low)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH21 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ ((Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0) < answer) ”
  &&  “ (h >= high) ”
  &&  “ (h > low) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ (FlappyFilteredStep lp lc m up down low high h answer ) ”
  &&  (((cur + (h * sizeof(INT)))) # Int  |-> (Znth h ((@replace_Znth Z) (h) (1000000000) (lc)) 0))
  **  (IntArray.missing_i cur h 0 (m + 1 ) ((@replace_Znth Z) (h) (1000000000) (lc)) )
  **  (IntArray.full prev (m + 1 ) lp )
.

Definition flappy_step_partial_solve_wit_30 :=
forall (lp: (@list Z)) (prev: Z) (cur: Z) (m: Z) (up: Z) (down: Z) (low: Z) (high: Z) (lc: (@list Z)) (h: Z) (answer: Z)  (PreH1 : ((Znth h lc 0) < answer)) (PreH2 : (h < high)) (PreH3 : (h > low)) (PreH4 : (h <= m)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (1 <= up)) (PreH8 : (up < m)) (PreH9 : (1 <= down)) (PreH10 : (down < m)) (PreH11 : (0 <= low)) (PreH12 : (low < m)) (PreH13 : ((low + 1 ) < high)) (PreH14 : (high <= (m + 1 ))) (PreH15 : (1 <= h)) (PreH16 : (h <= (m + 1 ))) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000)))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH21 : (FlappyFilteredStep lp lc m up down low high h answer )),
  (IntArray.full cur (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
|--
  “ ((Znth h lc 0) < answer) ”
  &&  “ (h < high) ”
  &&  “ (h > low) ”
  &&  “ (h <= m) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= up) ”
  &&  “ (up < m) ”
  &&  “ (1 <= down) ”
  &&  “ (down < m) ”
  &&  “ (0 <= low) ”
  &&  “ (low < m) ”
  &&  “ ((low + 1 ) < high) ”
  &&  “ (high <= (m + 1 )) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lp 0)) /\ ((Znth q lp 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000))) ”
  &&  “ (FlappyFilteredStep lp lc m up down low high h answer ) ”
  &&  (((cur + (h * sizeof(INT)))) # Int  |-> (Znth h lc 0))
  **  (IntArray.missing_i cur h 0 (m + 1 ) lc )
  **  (IntArray.full prev (m + 1 ) lp )
.

(*----- Function flappy -----*)

Definition flappy_safety_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (a0: (@list Z)) (b0: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z)  (PreH1 : (5 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (FlappyPre xs ys ls hs n m )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> (((Znth q a0 0) = 0) /\ ((Znth q b0 0) = 0)))),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a0 )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flappy_safety_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (a0: (@list Z)) (b0: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z)  (PreH1 : (5 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (FlappyPre xs ys ls hs n m )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> (((Znth q a0 0) = 0) /\ ((Znth q b0 0) = 0)))),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a0 )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition flappy_safety_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (a0: (@list Z)) (b0: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z)  (PreH1 : (5 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (FlappyPre xs ys ls hs n m )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> (((Znth q a0 0) = 0) /\ ((Znth q b0 0) = 0)))),
  ((( &( "h" ) )) # Int  |->_)
  **  (IntArray.full work_a (m + 1 ) ((@replace_Znth Z) (0) (1000000000) (a0)) )
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_safety_wit_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (b0: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (h: Z)  (PreH1 : (h <= m)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (1 <= h)) (PreH8 : (h <= (m + 1 ))) (PreH9 : ((Znth 0 a 0) = 1000000000)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0))) (PreH12 : forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0))),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flappy_safety_wit_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (b0: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (h: Z)  (PreH1 : (h <= m)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (1 <= h)) (PreH8 : (h <= (m + 1 ))) (PreH9 : ((Znth 0 a 0) = 1000000000)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0))) (PreH12 : forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0))),
  (IntArray.full work_a (m + 1 ) ((@replace_Znth Z) (h) (0) (a)) )
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition flappy_safety_wit_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (b0: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (h: Z)  (PreH1 : (h <= m)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (1 <= h)) (PreH8 : (h <= (m + 1 ))) (PreH9 : ((Znth 0 a 0) = 1000000000)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0))) (PreH12 : forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0))),
  (IntArray.full work_a (m + 1 ) ((@replace_Znth Z) (h) (0) (a)) )
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_safety_wit_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (b0: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (h: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (1 <= h)) (PreH8 : (h <= (m + 1 ))) (PreH9 : ((Znth 0 a 0) = 1000000000)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0))) (PreH12 : forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flappy_safety_wit_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (b0: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (h: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (1 <= h)) (PreH8 : (h <= (m + 1 ))) (PreH9 : ((Znth 0 a 0) = 1000000000)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0))) (PreH12 : forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0))),
  ((( &( "last" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flappy_safety_wit_9 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (b0: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (h: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (1 <= h)) (PreH8 : (h <= (m + 1 ))) (PreH9 : ((Znth 0 a 0) = 1000000000)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0))) (PreH12 : forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0))),
  ((( &( "passed" ) )) # Int  |->_)
  **  ((( &( "last" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flappy_safety_wit_10 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (b0: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (h: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (1 <= h)) (PreH8 : (h <= (m + 1 ))) (PreH9 : ((Znth 0 a 0) = 1000000000)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0))) (PreH12 : forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0))),
  ((( &( "minimum" ) )) # Int  |->_)
  **  ((( &( "passed" ) )) # Int  |-> 0)
  **  ((( &( "last" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flappy_safety_wit_11 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i < n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 0)) (PreH20 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flappy_safety_wit_12 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i < n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 1)) (PreH20 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flappy_safety_wit_13 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (last <> 0)) (PreH2 : (i < n)) (PreH3 : (5 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (FlappyPre xs ys ls hs n m )) (PreH8 : (h = (m + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= last)) (PreH12 : (last <= 1)) (PreH13 : (0 <= passed)) (PreH14 : (passed <= i)) (PreH15 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH16 : (0 <= minimum)) (PreH17 : (minimum < 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH20 : (last = 0)) (PreH21 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ False ”
.

Definition flappy_safety_wit_14 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (last = 0)) (PreH2 : (i < n)) (PreH3 : (5 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (FlappyPre xs ys ls hs n m )) (PreH8 : (h = (m + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= last)) (PreH12 : (last <= 1)) (PreH13 : (0 <= passed)) (PreH14 : (passed <= i)) (PreH15 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH16 : (0 <= minimum)) (PreH17 : (minimum < 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH20 : (last = 1)) (PreH21 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ False ”
.

Definition flappy_safety_wit_15 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1000000000)) (PreH3 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH4 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH5 : (last = 0)) (PreH6 : (i < n)) (PreH7 : (5 <= n)) (PreH8 : (n <= 10000)) (PreH9 : (5 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (FlappyPre xs ys ls hs n m )) (PreH12 : (h = (m + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= last)) (PreH16 : (last <= 1)) (PreH17 : (0 <= passed)) (PreH18 : (passed <= i)) (PreH19 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH20 : (0 <= minimum)) (PreH21 : (minimum < 1000000000)) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH23 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH24 : (last = 0)) (PreH25 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition flappy_safety_wit_16 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1000000000)) (PreH3 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH4 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH5 : (last <> 0)) (PreH6 : (i < n)) (PreH7 : (5 <= n)) (PreH8 : (n <= 10000)) (PreH9 : (5 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (FlappyPre xs ys ls hs n m )) (PreH12 : (h = (m + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= last)) (PreH16 : (last <= 1)) (PreH17 : (0 <= passed)) (PreH18 : (passed <= i)) (PreH19 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH20 : (0 <= minimum)) (PreH21 : (minimum < 1000000000)) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH23 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH24 : (last = 1)) (PreH25 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition flappy_safety_wit_17 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : (retval = 1000000000)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1000000000)) (PreH4 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH5 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH6 : (last = 0)) (PreH7 : (i < n)) (PreH8 : (5 <= n)) (PreH9 : (n <= 10000)) (PreH10 : (5 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (FlappyPre xs ys ls hs n m )) (PreH13 : (h = (m + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= last)) (PreH17 : (last <= 1)) (PreH18 : (0 <= passed)) (PreH19 : (passed <= i)) (PreH20 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH21 : (0 <= minimum)) (PreH22 : (minimum < 1000000000)) (PreH23 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH25 : (last = 0)) (PreH26 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flappy_safety_wit_18 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : (retval = 1000000000)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1000000000)) (PreH4 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH5 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH6 : (last <> 0)) (PreH7 : (i < n)) (PreH8 : (5 <= n)) (PreH9 : (n <= 10000)) (PreH10 : (5 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (FlappyPre xs ys ls hs n m )) (PreH13 : (h = (m + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= last)) (PreH17 : (last <= 1)) (PreH18 : (0 <= passed)) (PreH19 : (passed <= i)) (PreH20 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH21 : (0 <= minimum)) (PreH22 : (minimum < 1000000000)) (PreH23 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH25 : (last = 1)) (PreH26 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flappy_safety_wit_19 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) <= m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last = 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 0)) (PreH27 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((passed + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (passed + 1 )) ”
.

Definition flappy_safety_wit_20 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) <= m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last = 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 0)) (PreH27 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_safety_wit_21 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) <= m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last <> 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 1)) (PreH27 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((passed + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (passed + 1 )) ”
.

Definition flappy_safety_wit_22 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) <= m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last <> 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 1)) (PreH27 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_safety_wit_23 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) <= m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last = 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 0)) (PreH27 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> (passed + 1 ))
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((1 - last ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 - last )) ”
.

Definition flappy_safety_wit_24 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) <= m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last = 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 0)) (PreH27 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> (passed + 1 ))
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_safety_wit_25 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) <= m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last <> 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 1)) (PreH27 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> (passed + 1 ))
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((1 - last ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 - last )) ”
.

Definition flappy_safety_wit_26 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) <= m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last <> 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 1)) (PreH27 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> (passed + 1 ))
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_safety_wit_27 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) > m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last = 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 0)) (PreH27 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((1 - last ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 - last )) ”
.

Definition flappy_safety_wit_28 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) > m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last = 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 0)) (PreH27 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_safety_wit_29 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) > m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last <> 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 1)) (PreH27 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((1 - last ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 - last )) ”
.

Definition flappy_safety_wit_30 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) > m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last <> 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 1)) (PreH27 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_safety_wit_31 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) <= m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last = 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 0)) (PreH27 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> (1 - last ))
  **  ((( &( "passed" ) )) # Int  |-> (passed + 1 ))
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition flappy_safety_wit_32 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) <= m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last = 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 0)) (PreH27 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> (1 - last ))
  **  ((( &( "passed" ) )) # Int  |-> (passed + 1 ))
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_safety_wit_33 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) <= m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last <> 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 1)) (PreH27 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> (1 - last ))
  **  ((( &( "passed" ) )) # Int  |-> (passed + 1 ))
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition flappy_safety_wit_34 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) <= m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last <> 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 1)) (PreH27 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> (1 - last ))
  **  ((( &( "passed" ) )) # Int  |-> (passed + 1 ))
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_safety_wit_35 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) > m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last = 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 0)) (PreH27 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> (1 - last ))
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition flappy_safety_wit_36 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) > m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last = 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 0)) (PreH27 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> (1 - last ))
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_safety_wit_37 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) > m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last <> 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 1)) (PreH27 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> (1 - last ))
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition flappy_safety_wit_38 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) > m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last <> 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 1)) (PreH27 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> (1 - last ))
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_safety_wit_39 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i >= n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 0)) (PreH20 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_safety_wit_40 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i >= n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 1)) (PreH20 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flappy_entail_wit_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (a0: (@list Z)) (b0: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z)  (PreH1 : (5 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (FlappyPre xs ys ls hs n m )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> (((Znth q a0 0) = 0) /\ ((Znth q b0 0) = 0)))),
  ((( &( "h" ) )) # Int  |-> 1)
  **  (IntArray.full work_a (m + 1 ) ((@replace_Znth Z) (0) (1000000000) (a0)) )
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  EX (a: (@list Z))  (h: Z) ,
  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 a 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0)) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0)) ”
  &&  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (a0: (@list Z)) (b0: (@list Z)) (n: Z) (m: Z)  (PreH1 : (((@Zlength Z) (b0)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (hs)) = n)) (PreH3 : (((@Zlength Z) (ls)) = n)) (PreH4 : (((@Zlength Z) (ys)) = n)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (0) (1000000000) (a0)))) = (m + 1 ))) (PreH7 : (5 <= n)) (PreH8 : (n <= 10000)) (PreH9 : (5 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (FlappyPre xs ys ls hs n m )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> (((Znth q a0 0) = 0) /\ ((Znth q b0 0) = 0)))),
  TT && emp 
|--
  “ forall (q : Z), (((1 <= q) /\ (q < 1)) -> ((Znth q ((@replace_Znth Z) (0) (1000000000) (a0)) 0) = 0)) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0)) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (0) (1000000000) (a0)) 0)) /\ ((Znth q ((@replace_Znth Z) (0) (1000000000) (a0)) 0) <= 1000000000))) ”
  &&  “ ((Znth 0 ((@replace_Znth Z) (0) (1000000000) (a0)) 0) = 1000000000) ”
  &&  emp
).

Definition flappy_entail_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (a0: (@list Z)) (b0: (@list Z)) (n: Z) (m: Z)  (PreH1 : (((@Zlength Z) (b0)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (hs)) = n)) (PreH3 : (((@Zlength Z) (ls)) = n)) (PreH4 : (((@Zlength Z) (ys)) = n)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (0) (1000000000) (a0)))) = (m + 1 ))) (PreH7 : (5 <= n)) (PreH8 : (n <= 10000)) (PreH9 : (5 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (FlappyPre xs ys ls hs n m )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> (((Znth q a0 0) = 0) /\ ((Znth q b0 0) = 0)))),
  forall (q : Z), (((1 <= q) /\ (q < 1)) -> ((Znth q ((@replace_Znth Z) (0) (1000000000) (a0)) 0) = 0))
.

Definition flappy_entail_wit_1_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (a0: (@list Z)) (b0: (@list Z)) (n: Z) (m: Z)  (PreH1 : (((@Zlength Z) (b0)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (hs)) = n)) (PreH3 : (((@Zlength Z) (ls)) = n)) (PreH4 : (((@Zlength Z) (ys)) = n)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (0) (1000000000) (a0)))) = (m + 1 ))) (PreH7 : (5 <= n)) (PreH8 : (n <= 10000)) (PreH9 : (5 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (FlappyPre xs ys ls hs n m )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> (((Znth q a0 0) = 0) /\ ((Znth q b0 0) = 0)))),
  forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0))
.

Definition flappy_entail_wit_1_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (a0: (@list Z)) (b0: (@list Z)) (n: Z) (m: Z)  (PreH1 : (((@Zlength Z) (b0)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (hs)) = n)) (PreH3 : (((@Zlength Z) (ls)) = n)) (PreH4 : (((@Zlength Z) (ys)) = n)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (0) (1000000000) (a0)))) = (m + 1 ))) (PreH7 : (5 <= n)) (PreH8 : (n <= 10000)) (PreH9 : (5 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (FlappyPre xs ys ls hs n m )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> (((Znth q a0 0) = 0) /\ ((Znth q b0 0) = 0)))),
  forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (0) (1000000000) (a0)) 0)) /\ ((Znth q ((@replace_Znth Z) (0) (1000000000) (a0)) 0) <= 1000000000)))
.

Definition flappy_entail_wit_1_split_goal_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (a0: (@list Z)) (b0: (@list Z)) (n: Z) (m: Z)  (PreH1 : (((@Zlength Z) (b0)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (hs)) = n)) (PreH3 : (((@Zlength Z) (ls)) = n)) (PreH4 : (((@Zlength Z) (ys)) = n)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (0) (1000000000) (a0)))) = (m + 1 ))) (PreH7 : (5 <= n)) (PreH8 : (n <= 10000)) (PreH9 : (5 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (FlappyPre xs ys ls hs n m )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> (((Znth q a0 0) = 0) /\ ((Znth q b0 0) = 0)))),
  ((Znth 0 ((@replace_Znth Z) (0) (1000000000) (a0)) 0) = 1000000000)
.

Definition flappy_entail_wit_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (b0: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (h: Z)  (PreH1 : (h <= m)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (1 <= h)) (PreH8 : (h <= (m + 1 ))) (PreH9 : ((Znth 0 a 0) = 1000000000)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0))) (PreH12 : forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0))),
  (IntArray.full work_a (m + 1 ) ((@replace_Znth Z) (h) (0) (a)) )
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> (h + 1 ))
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  EX (a_2: (@list Z))  (h_2: Z) ,
  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (1 <= h_2) ”
  &&  “ (h_2 <= (m + 1 )) ”
  &&  “ ((Znth 0 a_2 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a_2 0)) /\ ((Znth q a_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0)) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q < h_2)) -> ((Znth q a_2 0) = 0)) ”
  &&  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a_2 )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (b0: (@list Z)) (n: Z) (m: Z) (a: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (b0)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (hs)) = n)) (PreH3 : (((@Zlength Z) (ls)) = n)) (PreH4 : (((@Zlength Z) (ys)) = n)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (h) (0) (a)))) = (m + 1 ))) (PreH7 : (h <= m)) (PreH8 : (5 <= n)) (PreH9 : (n <= 10000)) (PreH10 : (5 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (FlappyPre xs ys ls hs n m )) (PreH13 : (1 <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 a 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0))),
  TT && emp 
|--
  “ forall (q : Z), (((1 <= q) /\ (q < (h + 1 ))) -> ((Znth q ((@replace_Znth Z) (h) (0) (a)) 0) = 0)) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (h) (0) (a)) 0)) /\ ((Znth q ((@replace_Znth Z) (h) (0) (a)) 0) <= 1000000000))) ”
  &&  “ ((Znth 0 ((@replace_Znth Z) (h) (0) (a)) 0) = 1000000000) ”
  &&  emp
).

Definition flappy_entail_wit_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (b0: (@list Z)) (n: Z) (m: Z) (a: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (b0)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (hs)) = n)) (PreH3 : (((@Zlength Z) (ls)) = n)) (PreH4 : (((@Zlength Z) (ys)) = n)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (h) (0) (a)))) = (m + 1 ))) (PreH7 : (h <= m)) (PreH8 : (5 <= n)) (PreH9 : (n <= 10000)) (PreH10 : (5 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (FlappyPre xs ys ls hs n m )) (PreH13 : (1 <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 a 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0))),
  forall (q : Z), (((1 <= q) /\ (q < (h + 1 ))) -> ((Znth q ((@replace_Znth Z) (h) (0) (a)) 0) = 0))
.

Definition flappy_entail_wit_2_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (b0: (@list Z)) (n: Z) (m: Z) (a: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (b0)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (hs)) = n)) (PreH3 : (((@Zlength Z) (ls)) = n)) (PreH4 : (((@Zlength Z) (ys)) = n)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (h) (0) (a)))) = (m + 1 ))) (PreH7 : (h <= m)) (PreH8 : (5 <= n)) (PreH9 : (n <= 10000)) (PreH10 : (5 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (FlappyPre xs ys ls hs n m )) (PreH13 : (1 <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 a 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0))),
  forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q ((@replace_Znth Z) (h) (0) (a)) 0)) /\ ((Znth q ((@replace_Znth Z) (h) (0) (a)) 0) <= 1000000000)))
.

Definition flappy_entail_wit_2_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (b0: (@list Z)) (n: Z) (m: Z) (a: (@list Z)) (h: Z)  (PreH1 : (((@Zlength Z) (b0)) = (m + 1 ))) (PreH2 : (((@Zlength Z) (hs)) = n)) (PreH3 : (((@Zlength Z) (ls)) = n)) (PreH4 : (((@Zlength Z) (ys)) = n)) (PreH5 : (((@Zlength Z) (xs)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (h) (0) (a)))) = (m + 1 ))) (PreH7 : (h <= m)) (PreH8 : (5 <= n)) (PreH9 : (n <= 10000)) (PreH10 : (5 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (FlappyPre xs ys ls hs n m )) (PreH13 : (1 <= h)) (PreH14 : (h <= (m + 1 ))) (PreH15 : ((Znth 0 a 0) = 1000000000)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0))) (PreH18 : forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0))),
  ((Znth 0 ((@replace_Znth Z) (h) (0) (a)) 0) = 1000000000)
.

Definition flappy_entail_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (b0: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (h: Z)  (PreH1 : (h > m)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (1 <= h)) (PreH8 : (h <= (m + 1 ))) (PreH9 : ((Znth 0 a 0) = 1000000000)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0))) (PreH12 : forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0))),
  ((( &( "minimum" ) )) # Int  |-> 0)
  **  ((( &( "passed" ) )) # Int  |-> 0)
  **  ((( &( "last" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  (EX (a_2: (@list Z))  (b: (@list Z))  (h_2: Z)  (i: Z)  (last: Z)  (passed: Z)  (minimum: Z) ,
  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h_2 = (m + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= last) ”
  &&  “ (last <= 1) ”
  &&  “ (0 <= passed) ”
  &&  “ (passed <= i) ”
  &&  “ (passed = (FlappyPipes (hs) (m) (i))) ”
  &&  “ (0 <= minimum) ”
  &&  “ (minimum < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a_2 0)) /\ ((Znth q a_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000))) ”
  &&  “ (last = 0) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs a_2 m i minimum ) ”
  &&  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a_2 )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_))
  ||
  (EX (a_2: (@list Z))  (b: (@list Z))  (h_3: Z)  (i_2: Z)  (last_2: Z)  (passed_2: Z)  (minimum_2: Z) ,
  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h_3 = (m + 1 )) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= last_2) ”
  &&  “ (last_2 <= 1) ”
  &&  “ (0 <= passed_2) ”
  &&  “ (passed_2 <= i_2) ”
  &&  “ (passed_2 = (FlappyPipes (hs) (m) (i_2))) ”
  &&  “ (0 <= minimum_2) ”
  &&  “ (minimum_2 < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a_2 0)) /\ ((Znth q a_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000))) ”
  &&  “ (last_2 = 1) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs b m i_2 minimum_2 ) ”
  &&  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h_3)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "last" ) )) # Int  |-> last_2)
  **  ((( &( "passed" ) )) # Int  |-> passed_2)
  **  ((( &( "minimum" ) )) # Int  |-> minimum_2)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a_2 )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_))
.

Definition flappy_entail_wit_4_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) <= m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last = 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 0)) (PreH27 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  (IntArray.full low n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "last" ) )) # Int  |-> (1 - last ))
  **  ((( &( "passed" ) )) # Int  |-> (passed + 1 ))
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  (EX (a_2: (@list Z))  (b_2: (@list Z))  (h_2: Z)  (i_2: Z)  (last_2: Z)  (passed_2: Z)  (minimum_2: Z) ,
  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h_2 = (m + 1 )) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= last_2) ”
  &&  “ (last_2 <= 1) ”
  &&  “ (0 <= passed_2) ”
  &&  “ (passed_2 <= i_2) ”
  &&  “ (passed_2 = (FlappyPipes (hs) (m) (i_2))) ”
  &&  “ (0 <= minimum_2) ”
  &&  “ (minimum_2 < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a_2 0)) /\ ((Znth q a_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b_2 0)) /\ ((Znth q b_2 0) <= 1000000000))) ”
  &&  “ (last_2 = 0) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs a_2 m i_2 minimum_2 ) ”
  &&  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "last" ) )) # Int  |-> last_2)
  **  ((( &( "passed" ) )) # Int  |-> passed_2)
  **  ((( &( "minimum" ) )) # Int  |-> minimum_2)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a_2 )
  **  (IntArray.full work_b (m + 1 ) b_2 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_))
  ||
  (EX (a_2: (@list Z))  (b_2: (@list Z))  (h_3: Z)  (i_3: Z)  (last_3: Z)  (passed_3: Z)  (minimum_3: Z) ,
  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h_3 = (m + 1 )) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= last_3) ”
  &&  “ (last_3 <= 1) ”
  &&  “ (0 <= passed_3) ”
  &&  “ (passed_3 <= i_3) ”
  &&  “ (passed_3 = (FlappyPipes (hs) (m) (i_3))) ”
  &&  “ (0 <= minimum_3) ”
  &&  “ (minimum_3 < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a_2 0)) /\ ((Znth q a_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b_2 0)) /\ ((Znth q b_2 0) <= 1000000000))) ”
  &&  “ (last_3 = 1) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs b_2 m i_3 minimum_3 ) ”
  &&  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h_3)
  **  ((( &( "i" ) )) # Int  |-> i_3)
  **  ((( &( "last" ) )) # Int  |-> last_3)
  **  ((( &( "passed" ) )) # Int  |-> passed_3)
  **  ((( &( "minimum" ) )) # Int  |-> minimum_3)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a_2 )
  **  (IntArray.full work_b (m + 1 ) b_2 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_))
.

Definition flappy_entail_wit_4_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) <= m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last <> 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 1)) (PreH27 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  (IntArray.full low n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "last" ) )) # Int  |-> (1 - last ))
  **  ((( &( "passed" ) )) # Int  |-> (passed + 1 ))
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  (EX (a_2: (@list Z))  (b_2: (@list Z))  (h_2: Z)  (i_2: Z)  (last_2: Z)  (passed_2: Z)  (minimum_2: Z) ,
  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h_2 = (m + 1 )) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= last_2) ”
  &&  “ (last_2 <= 1) ”
  &&  “ (0 <= passed_2) ”
  &&  “ (passed_2 <= i_2) ”
  &&  “ (passed_2 = (FlappyPipes (hs) (m) (i_2))) ”
  &&  “ (0 <= minimum_2) ”
  &&  “ (minimum_2 < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a_2 0)) /\ ((Znth q a_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b_2 0)) /\ ((Znth q b_2 0) <= 1000000000))) ”
  &&  “ (last_2 = 0) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs a_2 m i_2 minimum_2 ) ”
  &&  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "last" ) )) # Int  |-> last_2)
  **  ((( &( "passed" ) )) # Int  |-> passed_2)
  **  ((( &( "minimum" ) )) # Int  |-> minimum_2)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a_2 )
  **  (IntArray.full work_b (m + 1 ) b_2 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_))
  ||
  (EX (a_2: (@list Z))  (b_2: (@list Z))  (h_3: Z)  (i_3: Z)  (last_3: Z)  (passed_3: Z)  (minimum_3: Z) ,
  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h_3 = (m + 1 )) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= last_3) ”
  &&  “ (last_3 <= 1) ”
  &&  “ (0 <= passed_3) ”
  &&  “ (passed_3 <= i_3) ”
  &&  “ (passed_3 = (FlappyPipes (hs) (m) (i_3))) ”
  &&  “ (0 <= minimum_3) ”
  &&  “ (minimum_3 < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a_2 0)) /\ ((Znth q a_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b_2 0)) /\ ((Znth q b_2 0) <= 1000000000))) ”
  &&  “ (last_3 = 1) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs b_2 m i_3 minimum_3 ) ”
  &&  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h_3)
  **  ((( &( "i" ) )) # Int  |-> i_3)
  **  ((( &( "last" ) )) # Int  |-> last_3)
  **  ((( &( "passed" ) )) # Int  |-> passed_3)
  **  ((( &( "minimum" ) )) # Int  |-> minimum_3)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a_2 )
  **  (IntArray.full work_b (m + 1 ) b_2 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_))
.

Definition flappy_entail_wit_4_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) > m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last = 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 0)) (PreH27 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  (IntArray.full low n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "last" ) )) # Int  |-> (1 - last ))
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  (EX (a_2: (@list Z))  (b_2: (@list Z))  (h_2: Z)  (i_2: Z)  (last_2: Z)  (passed_2: Z)  (minimum_2: Z) ,
  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h_2 = (m + 1 )) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= last_2) ”
  &&  “ (last_2 <= 1) ”
  &&  “ (0 <= passed_2) ”
  &&  “ (passed_2 <= i_2) ”
  &&  “ (passed_2 = (FlappyPipes (hs) (m) (i_2))) ”
  &&  “ (0 <= minimum_2) ”
  &&  “ (minimum_2 < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a_2 0)) /\ ((Znth q a_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b_2 0)) /\ ((Znth q b_2 0) <= 1000000000))) ”
  &&  “ (last_2 = 0) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs a_2 m i_2 minimum_2 ) ”
  &&  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "last" ) )) # Int  |-> last_2)
  **  ((( &( "passed" ) )) # Int  |-> passed_2)
  **  ((( &( "minimum" ) )) # Int  |-> minimum_2)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a_2 )
  **  (IntArray.full work_b (m + 1 ) b_2 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_))
  ||
  (EX (a_2: (@list Z))  (b_2: (@list Z))  (h_3: Z)  (i_3: Z)  (last_3: Z)  (passed_3: Z)  (minimum_3: Z) ,
  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h_3 = (m + 1 )) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= last_3) ”
  &&  “ (last_3 <= 1) ”
  &&  “ (0 <= passed_3) ”
  &&  “ (passed_3 <= i_3) ”
  &&  “ (passed_3 = (FlappyPipes (hs) (m) (i_3))) ”
  &&  “ (0 <= minimum_3) ”
  &&  “ (minimum_3 < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a_2 0)) /\ ((Znth q a_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b_2 0)) /\ ((Znth q b_2 0) <= 1000000000))) ”
  &&  “ (last_3 = 1) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs b_2 m i_3 minimum_3 ) ”
  &&  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h_3)
  **  ((( &( "i" ) )) # Int  |-> i_3)
  **  ((( &( "last" ) )) # Int  |-> last_3)
  **  ((( &( "passed" ) )) # Int  |-> passed_3)
  **  ((( &( "minimum" ) )) # Int  |-> minimum_3)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a_2 )
  **  (IntArray.full work_b (m + 1 ) b_2 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_))
.

Definition flappy_entail_wit_4_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : ((Znth i hs 0) > m)) (PreH2 : (retval <> 1000000000)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1000000000)) (PreH5 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH7 : (last <> 0)) (PreH8 : (i < n)) (PreH9 : (5 <= n)) (PreH10 : (n <= 10000)) (PreH11 : (5 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (FlappyPre xs ys ls hs n m )) (PreH14 : (h = (m + 1 ))) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1)) (PreH19 : (0 <= passed)) (PreH20 : (passed <= i)) (PreH21 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH22 : (0 <= minimum)) (PreH23 : (minimum < 1000000000)) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH26 : (last = 1)) (PreH27 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  (IntArray.full low n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "last" ) )) # Int  |-> (1 - last ))
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> retval)
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  (EX (a_2: (@list Z))  (b_2: (@list Z))  (h_2: Z)  (i_2: Z)  (last_2: Z)  (passed_2: Z)  (minimum_2: Z) ,
  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h_2 = (m + 1 )) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= last_2) ”
  &&  “ (last_2 <= 1) ”
  &&  “ (0 <= passed_2) ”
  &&  “ (passed_2 <= i_2) ”
  &&  “ (passed_2 = (FlappyPipes (hs) (m) (i_2))) ”
  &&  “ (0 <= minimum_2) ”
  &&  “ (minimum_2 < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a_2 0)) /\ ((Znth q a_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b_2 0)) /\ ((Znth q b_2 0) <= 1000000000))) ”
  &&  “ (last_2 = 0) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs a_2 m i_2 minimum_2 ) ”
  &&  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "last" ) )) # Int  |-> last_2)
  **  ((( &( "passed" ) )) # Int  |-> passed_2)
  **  ((( &( "minimum" ) )) # Int  |-> minimum_2)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a_2 )
  **  (IntArray.full work_b (m + 1 ) b_2 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_))
  ||
  (EX (a_2: (@list Z))  (b_2: (@list Z))  (h_3: Z)  (i_3: Z)  (last_3: Z)  (passed_3: Z)  (minimum_3: Z) ,
  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h_3 = (m + 1 )) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 <= n) ”
  &&  “ (0 <= last_3) ”
  &&  “ (last_3 <= 1) ”
  &&  “ (0 <= passed_3) ”
  &&  “ (passed_3 <= i_3) ”
  &&  “ (passed_3 = (FlappyPipes (hs) (m) (i_3))) ”
  &&  “ (0 <= minimum_3) ”
  &&  “ (minimum_3 < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a_2 0)) /\ ((Znth q a_2 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b_2 0)) /\ ((Znth q b_2 0) <= 1000000000))) ”
  &&  “ (last_3 = 1) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs b_2 m i_3 minimum_3 ) ”
  &&  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h_3)
  **  ((( &( "i" ) )) # Int  |-> i_3)
  **  ((( &( "last" ) )) # Int  |-> last_3)
  **  ((( &( "passed" ) )) # Int  |-> passed_3)
  **  ((( &( "minimum" ) )) # Int  |-> minimum_3)
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a_2 )
  **  (IntArray.full work_b (m + 1 ) b_2 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_))
.

Definition flappy_return_wit_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : (retval = 1000000000)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1000000000)) (PreH4 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH5 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH6 : (last = 0)) (PreH7 : (i < n)) (PreH8 : (5 <= n)) (PreH9 : (n <= 10000)) (PreH10 : (5 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (FlappyPre xs ys ls hs n m )) (PreH13 : (h = (m + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= last)) (PreH17 : (last <= 1)) (PreH18 : (0 <= passed)) (PreH19 : (passed <= i)) (PreH20 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH21 : (0 <= minimum)) (PreH22 : (minimum < 1000000000)) (PreH23 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH25 : (last = 0)) (PreH26 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  (IntArray.full low n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  ((out_success) # Int  |-> 0)
  **  ((out_value) # Int  |-> passed)
|--
  EX (a_2: (@list Z))  (b_2: (@list Z))  (success: Z)  (value: Z) ,
  “ (FlappySpec xs ys ls hs n m success value ) ”
  &&  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a_2 )
  **  (IntArray.full work_b (m + 1 ) b_2 )
  **  ((out_success) # Int  |-> success)
  **  ((out_value) # Int  |-> value)
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : (retval = 1000000000)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1000000000)) (PreH4 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH5 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH6 : (last = 0)) (PreH7 : (i < n)) (PreH8 : (5 <= n)) (PreH9 : (n <= 10000)) (PreH10 : (5 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (FlappyPre xs ys ls hs n m )) (PreH13 : (h = (m + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= last)) (PreH17 : (last <= 1)) (PreH18 : (0 <= passed)) (PreH19 : (passed <= i)) (PreH20 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH21 : (0 <= minimum)) (PreH22 : (minimum < 1000000000)) (PreH23 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH25 : (last = 0)) (PreH26 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  TT && emp 
|--
  “ (FlappySpec xs ys ls hs n m 0 passed ) ”
  &&  emp
).

Definition flappy_return_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : (retval = 1000000000)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1000000000)) (PreH4 : (FlappyFilteredStep a lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH5 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH6 : (last = 0)) (PreH7 : (i < n)) (PreH8 : (5 <= n)) (PreH9 : (n <= 10000)) (PreH10 : (5 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (FlappyPre xs ys ls hs n m )) (PreH13 : (h = (m + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= last)) (PreH17 : (last <= 1)) (PreH18 : (0 <= passed)) (PreH19 : (passed <= i)) (PreH20 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH21 : (0 <= minimum)) (PreH22 : (minimum < 1000000000)) (PreH23 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH25 : (last = 0)) (PreH26 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (FlappySpec xs ys ls hs n m 0 passed )
.

Definition flappy_return_wit_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : (retval = 1000000000)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1000000000)) (PreH4 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH5 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH6 : (last <> 0)) (PreH7 : (i < n)) (PreH8 : (5 <= n)) (PreH9 : (n <= 10000)) (PreH10 : (5 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (FlappyPre xs ys ls hs n m )) (PreH13 : (h = (m + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= last)) (PreH17 : (last <= 1)) (PreH18 : (0 <= passed)) (PreH19 : (passed <= i)) (PreH20 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH21 : (0 <= minimum)) (PreH22 : (minimum < 1000000000)) (PreH23 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH25 : (last = 1)) (PreH26 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) lc )
  **  (IntArray.full high n hs )
  **  (IntArray.full low n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  ((out_success) # Int  |-> 0)
  **  ((out_value) # Int  |-> passed)
|--
  EX (a_2: (@list Z))  (b_2: (@list Z))  (success: Z)  (value: Z) ,
  “ (FlappySpec xs ys ls hs n m success value ) ”
  &&  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a_2 )
  **  (IntArray.full work_b (m + 1 ) b_2 )
  **  ((out_success) # Int  |-> success)
  **  ((out_value) # Int  |-> value)
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : (retval = 1000000000)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1000000000)) (PreH4 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH5 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH6 : (last <> 0)) (PreH7 : (i < n)) (PreH8 : (5 <= n)) (PreH9 : (n <= 10000)) (PreH10 : (5 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (FlappyPre xs ys ls hs n m )) (PreH13 : (h = (m + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= last)) (PreH17 : (last <= 1)) (PreH18 : (0 <= passed)) (PreH19 : (passed <= i)) (PreH20 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH21 : (0 <= minimum)) (PreH22 : (minimum < 1000000000)) (PreH23 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH25 : (last = 1)) (PreH26 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  TT && emp 
|--
  “ (FlappySpec xs ys ls hs n m 0 passed ) ”
  &&  emp
).

Definition flappy_return_wit_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z) (retval: Z) (lc: (@list Z))  (PreH1 : (retval = 1000000000)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1000000000)) (PreH4 : (FlappyFilteredStep b lc m (Znth i xs 0) (Znth i ys 0) (Znth i ls 0) (Znth i hs 0) (m + 1 ) retval )) (PreH5 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q lc 0)) /\ ((Znth q lc 0) <= 1000000000)))) (PreH6 : (last <> 0)) (PreH7 : (i < n)) (PreH8 : (5 <= n)) (PreH9 : (n <= 10000)) (PreH10 : (5 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (FlappyPre xs ys ls hs n m )) (PreH13 : (h = (m + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= last)) (PreH17 : (last <= 1)) (PreH18 : (0 <= passed)) (PreH19 : (passed <= i)) (PreH20 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH21 : (0 <= minimum)) (PreH22 : (minimum < 1000000000)) (PreH23 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH25 : (last = 1)) (PreH26 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (FlappySpec xs ys ls hs n m 0 passed )
.

Definition flappy_return_wit_3 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i >= n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 0)) (PreH20 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |-> 1)
  **  ((out_value) # Int  |-> minimum)
|--
  EX (a_2: (@list Z))  (b_2: (@list Z))  (success: Z)  (value: Z) ,
  “ (FlappySpec xs ys ls hs n m success value ) ”
  &&  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a_2 )
  **  (IntArray.full work_b (m + 1 ) b_2 )
  **  ((out_success) # Int  |-> success)
  **  ((out_value) # Int  |-> value)
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i >= n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 0)) (PreH20 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  TT && emp 
|--
  “ (FlappySpec xs ys ls hs n m 1 minimum ) ”
  &&  emp
).

Definition flappy_return_wit_3_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i >= n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 0)) (PreH20 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (FlappySpec xs ys ls hs n m 1 minimum )
.

Definition flappy_return_wit_4 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i >= n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 1)) (PreH20 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |-> 1)
  **  ((out_value) # Int  |-> minimum)
|--
  EX (a_2: (@list Z))  (b_2: (@list Z))  (success: Z)  (value: Z) ,
  “ (FlappySpec xs ys ls hs n m success value ) ”
  &&  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a_2 )
  **  (IntArray.full work_b (m + 1 ) b_2 )
  **  ((out_success) # Int  |-> success)
  **  ((out_value) # Int  |-> value)
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i >= n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 1)) (PreH20 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  TT && emp 
|--
  “ (FlappySpec xs ys ls hs n m 1 minimum ) ”
  &&  emp
).

Definition flappy_return_wit_4_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i >= n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 1)) (PreH20 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (FlappySpec xs ys ls hs n m 1 minimum )
.

Definition flappy_partial_solve_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (a0: (@list Z)) (b0: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z)  (PreH1 : (5 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (5 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (FlappyPre xs ys ls hs n m )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> (((Znth q a0 0) = 0) /\ ((Znth q b0 0) = 0)))),
  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a0 )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> (((Znth q a0 0) = 0) /\ ((Znth q b0 0) = 0))) ”
  &&  (((work_a + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i work_a 0 0 (m + 1 ) a0 )
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
.

Definition flappy_partial_solve_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (b0: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (h: Z)  (PreH1 : (h <= m)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (1 <= h)) (PreH8 : (h <= (m + 1 ))) (PreH9 : ((Znth 0 a 0) = 1000000000)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0))) (PreH12 : forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0))),
  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (h <= m) ”
  &&  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= (m + 1 )) ”
  &&  “ ((Znth 0 a 0) = 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((Znth q b0 0) = 0)) ”
  &&  “ forall (q : Z), (((1 <= q) /\ (q < h)) -> ((Znth q a 0) = 0)) ”
  &&  (((work_a + (h * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i work_a h 0 (m + 1 ) a )
  **  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_b (m + 1 ) b0 )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
.

Definition flappy_partial_solve_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i < n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 0)) (PreH20 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (i < n) ”
  &&  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h = (m + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= last) ”
  &&  “ (last <= 1) ”
  &&  “ (0 <= passed) ”
  &&  “ (passed <= i) ”
  &&  “ (passed = (FlappyPipes (hs) (m) (i))) ”
  &&  “ (0 <= minimum) ”
  &&  “ (minimum < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000))) ”
  &&  “ (last = 0) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs a m i minimum ) ”
  &&  (((up + (i * sizeof(INT)))) # Int  |-> (Znth i xs 0))
  **  (IntArray.missing_i up i 0 n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
.

Definition flappy_partial_solve_wit_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i < n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 1)) (PreH20 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (i < n) ”
  &&  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h = (m + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= last) ”
  &&  “ (last <= 1) ”
  &&  “ (0 <= passed) ”
  &&  “ (passed <= i) ”
  &&  “ (passed = (FlappyPipes (hs) (m) (i))) ”
  &&  “ (0 <= minimum) ”
  &&  “ (minimum < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000))) ”
  &&  “ (last = 1) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs b m i minimum ) ”
  &&  (((up + (i * sizeof(INT)))) # Int  |-> (Znth i xs 0))
  **  (IntArray.missing_i up i 0 n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
.

Definition flappy_partial_solve_wit_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i < n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 0)) (PreH20 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (i < n) ”
  &&  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h = (m + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= last) ”
  &&  “ (last <= 1) ”
  &&  “ (0 <= passed) ”
  &&  “ (passed <= i) ”
  &&  “ (passed = (FlappyPipes (hs) (m) (i))) ”
  &&  “ (0 <= minimum) ”
  &&  “ (minimum < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000))) ”
  &&  “ (last = 0) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs a m i minimum ) ”
  &&  (((down + (i * sizeof(INT)))) # Int  |-> (Znth i ys 0))
  **  (IntArray.missing_i down i 0 n ys )
  **  (IntArray.full up n xs )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
.

Definition flappy_partial_solve_wit_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i < n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 1)) (PreH20 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full up n xs )
  **  (IntArray.full down n ys )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (i < n) ”
  &&  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h = (m + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= last) ”
  &&  “ (last <= 1) ”
  &&  “ (0 <= passed) ”
  &&  “ (passed <= i) ”
  &&  “ (passed = (FlappyPipes (hs) (m) (i))) ”
  &&  “ (0 <= minimum) ”
  &&  “ (minimum < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000))) ”
  &&  “ (last = 1) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs b m i minimum ) ”
  &&  (((down + (i * sizeof(INT)))) # Int  |-> (Znth i ys 0))
  **  (IntArray.missing_i down i 0 n ys )
  **  (IntArray.full up n xs )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
.

Definition flappy_partial_solve_wit_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i < n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 0)) (PreH20 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (i < n) ”
  &&  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h = (m + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= last) ”
  &&  “ (last <= 1) ”
  &&  “ (0 <= passed) ”
  &&  “ (passed <= i) ”
  &&  “ (passed = (FlappyPipes (hs) (m) (i))) ”
  &&  “ (0 <= minimum) ”
  &&  “ (minimum < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000))) ”
  &&  “ (last = 0) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs a m i minimum ) ”
  &&  (((low + (i * sizeof(INT)))) # Int  |-> (Znth i ls 0))
  **  (IntArray.missing_i low i 0 n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
.

Definition flappy_partial_solve_wit_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i < n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 1)) (PreH20 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  (IntArray.full low n ls )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (i < n) ”
  &&  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h = (m + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= last) ”
  &&  “ (last <= 1) ”
  &&  “ (0 <= passed) ”
  &&  “ (passed <= i) ”
  &&  “ (passed = (FlappyPipes (hs) (m) (i))) ”
  &&  “ (0 <= minimum) ”
  &&  “ (minimum < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000))) ”
  &&  “ (last = 1) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs b m i minimum ) ”
  &&  (((low + (i * sizeof(INT)))) # Int  |-> (Znth i ls 0))
  **  (IntArray.missing_i low i 0 n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
.

Definition flappy_partial_solve_wit_9 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i < n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 0)) (PreH20 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full low n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (i < n) ”
  &&  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h = (m + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= last) ”
  &&  “ (last <= 1) ”
  &&  “ (0 <= passed) ”
  &&  “ (passed <= i) ”
  &&  “ (passed = (FlappyPipes (hs) (m) (i))) ”
  &&  “ (0 <= minimum) ”
  &&  “ (minimum < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000))) ”
  &&  “ (last = 0) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs a m i minimum ) ”
  &&  (((high + (i * sizeof(INT)))) # Int  |-> (Znth i hs 0))
  **  (IntArray.missing_i high i 0 n hs )
  **  (IntArray.full low n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
.

Definition flappy_partial_solve_wit_10 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (i < n)) (PreH2 : (5 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (5 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (FlappyPre xs ys ls hs n m )) (PreH7 : (h = (m + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= last)) (PreH11 : (last <= 1)) (PreH12 : (0 <= passed)) (PreH13 : (passed <= i)) (PreH14 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH15 : (0 <= minimum)) (PreH16 : (minimum < 1000000000)) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH19 : (last = 1)) (PreH20 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full low n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  (IntArray.full high n hs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (i < n) ”
  &&  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h = (m + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= last) ”
  &&  “ (last <= 1) ”
  &&  “ (0 <= passed) ”
  &&  “ (passed <= i) ”
  &&  “ (passed = (FlappyPipes (hs) (m) (i))) ”
  &&  “ (0 <= minimum) ”
  &&  “ (minimum < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000))) ”
  &&  “ (last = 1) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs b m i minimum ) ”
  &&  (((high + (i * sizeof(INT)))) # Int  |-> (Znth i hs 0))
  **  (IntArray.missing_i high i 0 n hs )
  **  (IntArray.full low n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
.

Definition flappy_partial_solve_wit_11_pure :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (last = 0)) (PreH2 : (i < n)) (PreH3 : (5 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (FlappyPre xs ys ls hs n m )) (PreH8 : (h = (m + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= last)) (PreH12 : (last <= 1)) (PreH13 : (0 <= passed)) (PreH14 : (passed <= i)) (PreH15 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH16 : (0 <= minimum)) (PreH17 : (minimum < 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH20 : (last = 0)) (PreH21 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((Znth i hs 0) <= (m + 1 )) ”
  &&  “ (((Znth i ls 0) + 1 ) < (Znth i hs 0)) ”
  &&  “ ((Znth i ls 0) < m) ”
  &&  “ (0 <= (Znth i ls 0)) ”
  &&  “ ((Znth i ys 0) < m) ”
  &&  “ (1 <= (Znth i ys 0)) ”
  &&  “ ((Znth i xs 0) < m) ”
  &&  “ (1 <= (Znth i xs 0)) ”
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last = 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 0)) (PreH43 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= (Znth i xs 0)) ”
  &&  “ ((Znth i xs 0) < m) ”
  &&  “ (1 <= (Znth i ys 0)) ”
  &&  “ ((Znth i ys 0) < m) ”
  &&  “ (0 <= (Znth i ls 0)) ”
  &&  “ ((Znth i ls 0) < m) ”
  &&  “ (((Znth i ls 0) + 1 ) < (Znth i hs 0)) ”
  &&  “ ((Znth i hs 0) <= (m + 1 )) ”
).

Definition flappy_partial_solve_wit_11_pure_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last = 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 0)) (PreH43 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= (Znth i xs 0)) ”
.

Definition flappy_partial_solve_wit_11_pure_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last = 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 0)) (PreH43 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((Znth i xs 0) < m) ”
.

Definition flappy_partial_solve_wit_11_pure_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last = 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 0)) (PreH43 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= (Znth i ys 0)) ”
.

Definition flappy_partial_solve_wit_11_pure_split_goal_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last = 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 0)) (PreH43 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((Znth i ys 0) < m) ”
.

Definition flappy_partial_solve_wit_11_pure_split_goal_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last = 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 0)) (PreH43 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (0 <= (Znth i ls 0)) ”
.

Definition flappy_partial_solve_wit_11_pure_split_goal_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last = 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 0)) (PreH43 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((Znth i ls 0) < m) ”
.

Definition flappy_partial_solve_wit_11_pure_split_goal_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last = 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 0)) (PreH43 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (((Znth i ls 0) + 1 ) < (Znth i hs 0)) ”
.

Definition flappy_partial_solve_wit_11_pure_split_goal_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last = 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 0)) (PreH43 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((Znth i hs 0) <= (m + 1 )) ”
.

Definition flappy_partial_solve_wit_11_aux :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (last = 0)) (PreH2 : (i < n)) (PreH3 : (5 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (FlappyPre xs ys ls hs n m )) (PreH8 : (h = (m + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= last)) (PreH12 : (last <= 1)) (PreH13 : (0 <= passed)) (PreH14 : (passed <= i)) (PreH15 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH16 : (0 <= minimum)) (PreH17 : (minimum < 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH20 : (last = 0)) (PreH21 : (FlappyPrefixOpt xs ys ls hs a m i minimum )),
  (IntArray.full high n hs )
  **  (IntArray.full low n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= (Znth i xs 0)) ”
  &&  “ ((Znth i xs 0) < m) ”
  &&  “ (1 <= (Znth i ys 0)) ”
  &&  “ ((Znth i ys 0) < m) ”
  &&  “ (0 <= (Znth i ls 0)) ”
  &&  “ ((Znth i ls 0) < m) ”
  &&  “ (((Znth i ls 0) + 1 ) < (Znth i hs 0)) ”
  &&  “ ((Znth i hs 0) <= (m + 1 )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000))) ”
  &&  “ (last = 0) ”
  &&  “ (i < n) ”
  &&  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h = (m + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= last) ”
  &&  “ (last <= 1) ”
  &&  “ (0 <= passed) ”
  &&  “ (passed <= i) ”
  &&  “ (passed = (FlappyPipes (hs) (m) (i))) ”
  &&  “ (0 <= minimum) ”
  &&  “ (minimum < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000))) ”
  &&  “ (last = 0) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs a m i minimum ) ”
  &&  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full high n hs )
  **  (IntArray.full low n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
.

Definition flappy_partial_solve_wit_11 := flappy_partial_solve_wit_11_pure -> flappy_partial_solve_wit_11_aux.

Definition flappy_partial_solve_wit_12_pure :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (last <> 0)) (PreH2 : (i < n)) (PreH3 : (5 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (FlappyPre xs ys ls hs n m )) (PreH8 : (h = (m + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= last)) (PreH12 : (last <= 1)) (PreH13 : (0 <= passed)) (PreH14 : (passed <= i)) (PreH15 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH16 : (0 <= minimum)) (PreH17 : (minimum < 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH20 : (last = 1)) (PreH21 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((Znth i hs 0) <= (m + 1 )) ”
  &&  “ (((Znth i ls 0) + 1 ) < (Znth i hs 0)) ”
  &&  “ ((Znth i ls 0) < m) ”
  &&  “ (0 <= (Znth i ls 0)) ”
  &&  “ ((Znth i ys 0) < m) ”
  &&  “ (1 <= (Znth i ys 0)) ”
  &&  “ ((Znth i xs 0) < m) ”
  &&  “ (1 <= (Znth i xs 0)) ”
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last <> 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 1)) (PreH43 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= (Znth i xs 0)) ”
  &&  “ ((Znth i xs 0) < m) ”
  &&  “ (1 <= (Znth i ys 0)) ”
  &&  “ ((Znth i ys 0) < m) ”
  &&  “ (0 <= (Znth i ls 0)) ”
  &&  “ ((Znth i ls 0) < m) ”
  &&  “ (((Znth i ls 0) + 1 ) < (Znth i hs 0)) ”
  &&  “ ((Znth i hs 0) <= (m + 1 )) ”
).

Definition flappy_partial_solve_wit_12_pure_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last <> 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 1)) (PreH43 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= (Znth i xs 0)) ”
.

Definition flappy_partial_solve_wit_12_pure_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last <> 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 1)) (PreH43 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((Znth i xs 0) < m) ”
.

Definition flappy_partial_solve_wit_12_pure_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last <> 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 1)) (PreH43 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (1 <= (Znth i ys 0)) ”
.

Definition flappy_partial_solve_wit_12_pure_split_goal_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last <> 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 1)) (PreH43 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((Znth i ys 0) < m) ”
.

Definition flappy_partial_solve_wit_12_pure_split_goal_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last <> 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 1)) (PreH43 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (0 <= (Znth i ls 0)) ”
.

Definition flappy_partial_solve_wit_12_pure_split_goal_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last <> 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 1)) (PreH43 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((Znth i ls 0) < m) ”
.

Definition flappy_partial_solve_wit_12_pure_split_goal_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last <> 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 1)) (PreH43 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (((Znth i ls 0) + 1 ) < (Znth i hs 0)) ”
.

Definition flappy_partial_solve_wit_12_pure_split_goal_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (passed <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth i xs 0) <= INT_MAX)) (PreH9 : ((Znth i ys 0) <= INT_MAX)) (PreH10 : ((Znth i ls 0) <= INT_MAX)) (PreH11 : ((Znth i hs 0) <= INT_MAX)) (PreH12 : (minimum >= INT_MIN)) (PreH13 : (passed >= INT_MIN)) (PreH14 : (last >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (h >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Znth i xs 0) >= INT_MIN)) (PreH20 : ((Znth i ys 0) >= INT_MIN)) (PreH21 : ((Znth i ls 0) >= INT_MIN)) (PreH22 : ((Znth i hs 0) >= INT_MIN)) (PreH23 : (last <> 0)) (PreH24 : (i < n)) (PreH25 : (5 <= n)) (PreH26 : (n <= 10000)) (PreH27 : (5 <= m)) (PreH28 : (m <= 1000)) (PreH29 : (FlappyPre xs ys ls hs n m )) (PreH30 : (h = (m + 1 ))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (0 <= last)) (PreH34 : (last <= 1)) (PreH35 : (0 <= passed)) (PreH36 : (passed <= i)) (PreH37 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH38 : (0 <= minimum)) (PreH39 : (minimum < 1000000000)) (PreH40 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH41 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH42 : (last = 1)) (PreH43 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full high n hs )
  **  ((( &( "ceiling" ) )) # Int  |-> (Znth i hs 0))
  **  (IntArray.full low n ls )
  **  ((( &( "l" ) )) # Int  |-> (Znth i ls 0))
  **  (IntArray.full down n ys )
  **  ((( &( "y" ) )) # Int  |-> (Znth i ys 0))
  **  (IntArray.full up n xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth i xs 0))
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "down" ) )) # Ptr  |-> down)
  **  ((( &( "low" ) )) # Ptr  |-> low)
  **  ((( &( "high" ) )) # Ptr  |-> high)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "work_a" ) )) # Ptr  |-> work_a)
  **  ((( &( "work_b" ) )) # Ptr  |-> work_b)
  **  ((( &( "out_success" ) )) # Ptr  |-> out_success)
  **  ((( &( "out_value" ) )) # Ptr  |-> out_value)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "passed" ) )) # Int  |-> passed)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ ((Znth i hs 0) <= (m + 1 )) ”
.

Definition flappy_partial_solve_wit_12_aux :=
forall (xs: (@list Z)) (ys: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (up: Z) (down: Z) (low: Z) (high: Z) (n: Z) (m: Z) (work_a: Z) (work_b: Z) (out_success: Z) (out_value: Z) (a: (@list Z)) (b: (@list Z)) (h: Z) (i: Z) (last: Z) (passed: Z) (minimum: Z)  (PreH1 : (last <> 0)) (PreH2 : (i < n)) (PreH3 : (5 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (5 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (FlappyPre xs ys ls hs n m )) (PreH8 : (h = (m + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= last)) (PreH12 : (last <= 1)) (PreH13 : (0 <= passed)) (PreH14 : (passed <= i)) (PreH15 : (passed = (FlappyPipes (hs) (m) (i)))) (PreH16 : (0 <= minimum)) (PreH17 : (minimum < 1000000000)) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000)))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000)))) (PreH20 : (last = 1)) (PreH21 : (FlappyPrefixOpt xs ys ls hs b m i minimum )),
  (IntArray.full high n hs )
  **  (IntArray.full low n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full work_b (m + 1 ) b )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
|--
  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (1 <= (Znth i xs 0)) ”
  &&  “ ((Znth i xs 0) < m) ”
  &&  “ (1 <= (Znth i ys 0)) ”
  &&  “ ((Znth i ys 0) < m) ”
  &&  “ (0 <= (Znth i ls 0)) ”
  &&  “ ((Znth i ls 0) < m) ”
  &&  “ (((Znth i ls 0) + 1 ) < (Znth i hs 0)) ”
  &&  “ ((Znth i hs 0) <= (m + 1 )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000))) ”
  &&  “ (last <> 0) ”
  &&  “ (i < n) ”
  &&  “ (5 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (5 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (FlappyPre xs ys ls hs n m ) ”
  &&  “ (h = (m + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= last) ”
  &&  “ (last <= 1) ”
  &&  “ (0 <= passed) ”
  &&  “ (passed <= i) ”
  &&  “ (passed = (FlappyPipes (hs) (m) (i))) ”
  &&  “ (0 <= minimum) ”
  &&  “ (minimum < 1000000000) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q a 0)) /\ ((Znth q a 0) <= 1000000000))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= m)) -> ((0 <= (Znth q b 0)) /\ ((Znth q b 0) <= 1000000000))) ”
  &&  “ (last = 1) ”
  &&  “ (FlappyPrefixOpt xs ys ls hs b m i minimum ) ”
  &&  (IntArray.full work_b (m + 1 ) b )
  **  (IntArray.full work_a (m + 1 ) a )
  **  (IntArray.full high n hs )
  **  (IntArray.full low n ls )
  **  (IntArray.full down n ys )
  **  (IntArray.full up n xs )
  **  ((out_success) # Int  |->_)
  **  ((out_value) # Int  |->_)
.

Definition flappy_partial_solve_wit_12 := flappy_partial_solve_wit_12_pure -> flappy_partial_solve_wit_12_aux.

Module Type VC_Correct.


Axiom proof_of_flappy_step_safety_wit_1 : flappy_step_safety_wit_1.
Axiom proof_of_flappy_step_safety_wit_2 : flappy_step_safety_wit_2.
Axiom proof_of_flappy_step_safety_wit_3 : flappy_step_safety_wit_3.
Axiom proof_of_flappy_step_safety_wit_4 : flappy_step_safety_wit_4.
Axiom proof_of_flappy_step_safety_wit_5 : flappy_step_safety_wit_5.
Axiom proof_of_flappy_step_safety_wit_6 : flappy_step_safety_wit_6.
Axiom proof_of_flappy_step_safety_wit_7 : flappy_step_safety_wit_7.
Axiom proof_of_flappy_step_safety_wit_8 : flappy_step_safety_wit_8.
Axiom proof_of_flappy_step_safety_wit_9 : flappy_step_safety_wit_9.
Axiom proof_of_flappy_step_safety_wit_10 : flappy_step_safety_wit_10.
Axiom proof_of_flappy_step_safety_wit_11 : flappy_step_safety_wit_11.
Axiom proof_of_flappy_step_safety_wit_12 : flappy_step_safety_wit_12.
Axiom proof_of_flappy_step_safety_wit_13 : flappy_step_safety_wit_13.
Axiom proof_of_flappy_step_safety_wit_14 : flappy_step_safety_wit_14.
Axiom proof_of_flappy_step_safety_wit_15 : flappy_step_safety_wit_15.
Axiom proof_of_flappy_step_safety_wit_16 : flappy_step_safety_wit_16.
Axiom proof_of_flappy_step_safety_wit_17 : flappy_step_safety_wit_17.
Axiom proof_of_flappy_step_safety_wit_18 : flappy_step_safety_wit_18.
Axiom proof_of_flappy_step_safety_wit_19 : flappy_step_safety_wit_19.
Axiom proof_of_flappy_step_safety_wit_20 : flappy_step_safety_wit_20.
Axiom proof_of_flappy_step_safety_wit_21 : flappy_step_safety_wit_21.
Axiom proof_of_flappy_step_safety_wit_22 : flappy_step_safety_wit_22.
Axiom proof_of_flappy_step_safety_wit_23 : flappy_step_safety_wit_23.
Axiom proof_of_flappy_step_safety_wit_24 : flappy_step_safety_wit_24.
Axiom proof_of_flappy_step_safety_wit_25 : flappy_step_safety_wit_25.
Axiom proof_of_flappy_step_safety_wit_26 : flappy_step_safety_wit_26.
Axiom proof_of_flappy_step_safety_wit_27 : flappy_step_safety_wit_27.
Axiom proof_of_flappy_step_safety_wit_28 : flappy_step_safety_wit_28.
Axiom proof_of_flappy_step_safety_wit_29 : flappy_step_safety_wit_29.
Axiom proof_of_flappy_step_safety_wit_30 : flappy_step_safety_wit_30.
Axiom proof_of_flappy_step_safety_wit_31 : flappy_step_safety_wit_31.
Axiom proof_of_flappy_step_safety_wit_32 : flappy_step_safety_wit_32.
Axiom proof_of_flappy_step_safety_wit_33 : flappy_step_safety_wit_33.
Axiom proof_of_flappy_step_safety_wit_34 : flappy_step_safety_wit_34.
Axiom proof_of_flappy_step_safety_wit_35 : flappy_step_safety_wit_35.
Axiom proof_of_flappy_step_safety_wit_36 : flappy_step_safety_wit_36.
Axiom proof_of_flappy_step_safety_wit_37 : flappy_step_safety_wit_37.
Axiom proof_of_flappy_step_safety_wit_38 : flappy_step_safety_wit_38.
Axiom proof_of_flappy_step_safety_wit_39 : flappy_step_safety_wit_39.
Axiom proof_of_flappy_step_safety_wit_40 : flappy_step_safety_wit_40.
Axiom proof_of_flappy_step_safety_wit_41 : flappy_step_safety_wit_41.
Axiom proof_of_flappy_step_safety_wit_42 : flappy_step_safety_wit_42.
Axiom proof_of_flappy_step_safety_wit_43 : flappy_step_safety_wit_43.
Axiom proof_of_flappy_step_safety_wit_44 : flappy_step_safety_wit_44.
Axiom proof_of_flappy_step_safety_wit_45 : flappy_step_safety_wit_45.
Axiom proof_of_flappy_step_safety_wit_46 : flappy_step_safety_wit_46.
Axiom proof_of_flappy_step_safety_wit_47 : flappy_step_safety_wit_47.
Axiom proof_of_flappy_step_safety_wit_48 : flappy_step_safety_wit_48.
Axiom proof_of_flappy_step_safety_wit_49 : flappy_step_safety_wit_49.
Axiom proof_of_flappy_step_safety_wit_50 : flappy_step_safety_wit_50.
Axiom proof_of_flappy_step_safety_wit_51 : flappy_step_safety_wit_51.
Axiom proof_of_flappy_step_safety_wit_52 : flappy_step_safety_wit_52.
Axiom proof_of_flappy_step_safety_wit_53 : flappy_step_safety_wit_53.
Axiom proof_of_flappy_step_safety_wit_54 : flappy_step_safety_wit_54.
Axiom proof_of_flappy_step_safety_wit_55 : flappy_step_safety_wit_55.
Axiom proof_of_flappy_step_safety_wit_56 : flappy_step_safety_wit_56.
Axiom proof_of_flappy_step_safety_wit_57 : flappy_step_safety_wit_57.
Axiom proof_of_flappy_step_entail_wit_1 : flappy_step_entail_wit_1.
Axiom proof_of_flappy_step_entail_wit_2 : flappy_step_entail_wit_2.
Axiom proof_of_flappy_step_entail_wit_3 : flappy_step_entail_wit_3.
Axiom proof_of_flappy_step_entail_wit_4_1 : flappy_step_entail_wit_4_1.
Axiom proof_of_flappy_step_entail_wit_4_2 : flappy_step_entail_wit_4_2.
Axiom proof_of_flappy_step_entail_wit_4_3 : flappy_step_entail_wit_4_3.
Axiom proof_of_flappy_step_entail_wit_4_4 : flappy_step_entail_wit_4_4.
Axiom proof_of_flappy_step_entail_wit_4_5 : flappy_step_entail_wit_4_5.
Axiom proof_of_flappy_step_entail_wit_4_6 : flappy_step_entail_wit_4_6.
Axiom proof_of_flappy_step_entail_wit_4_7 : flappy_step_entail_wit_4_7.
Axiom proof_of_flappy_step_entail_wit_4_8 : flappy_step_entail_wit_4_8.
Axiom proof_of_flappy_step_entail_wit_5 : flappy_step_entail_wit_5.
Axiom proof_of_flappy_step_entail_wit_6_1 : flappy_step_entail_wit_6_1.
Axiom proof_of_flappy_step_entail_wit_6_2 : flappy_step_entail_wit_6_2.
Axiom proof_of_flappy_step_entail_wit_7 : flappy_step_entail_wit_7.
Axiom proof_of_flappy_step_entail_wit_8_1 : flappy_step_entail_wit_8_1.
Axiom proof_of_flappy_step_entail_wit_8_2 : flappy_step_entail_wit_8_2.
Axiom proof_of_flappy_step_entail_wit_8_3 : flappy_step_entail_wit_8_3.
Axiom proof_of_flappy_step_entail_wit_8_4 : flappy_step_entail_wit_8_4.
Axiom proof_of_flappy_step_entail_wit_8_5 : flappy_step_entail_wit_8_5.
Axiom proof_of_flappy_step_entail_wit_8_6 : flappy_step_entail_wit_8_6.
Axiom proof_of_flappy_step_return_wit_1 : flappy_step_return_wit_1.
Axiom proof_of_flappy_step_partial_solve_wit_1 : flappy_step_partial_solve_wit_1.
Axiom proof_of_flappy_step_partial_solve_wit_2 : flappy_step_partial_solve_wit_2.
Axiom proof_of_flappy_step_partial_solve_wit_3 : flappy_step_partial_solve_wit_3.
Axiom proof_of_flappy_step_partial_solve_wit_4 : flappy_step_partial_solve_wit_4.
Axiom proof_of_flappy_step_partial_solve_wit_5 : flappy_step_partial_solve_wit_5.
Axiom proof_of_flappy_step_partial_solve_wit_6 : flappy_step_partial_solve_wit_6.
Axiom proof_of_flappy_step_partial_solve_wit_7 : flappy_step_partial_solve_wit_7.
Axiom proof_of_flappy_step_partial_solve_wit_8 : flappy_step_partial_solve_wit_8.
Axiom proof_of_flappy_step_partial_solve_wit_9 : flappy_step_partial_solve_wit_9.
Axiom proof_of_flappy_step_partial_solve_wit_10 : flappy_step_partial_solve_wit_10.
Axiom proof_of_flappy_step_partial_solve_wit_11 : flappy_step_partial_solve_wit_11.
Axiom proof_of_flappy_step_partial_solve_wit_12 : flappy_step_partial_solve_wit_12.
Axiom proof_of_flappy_step_partial_solve_wit_13 : flappy_step_partial_solve_wit_13.
Axiom proof_of_flappy_step_partial_solve_wit_14 : flappy_step_partial_solve_wit_14.
Axiom proof_of_flappy_step_partial_solve_wit_15 : flappy_step_partial_solve_wit_15.
Axiom proof_of_flappy_step_partial_solve_wit_16 : flappy_step_partial_solve_wit_16.
Axiom proof_of_flappy_step_partial_solve_wit_17 : flappy_step_partial_solve_wit_17.
Axiom proof_of_flappy_step_partial_solve_wit_18 : flappy_step_partial_solve_wit_18.
Axiom proof_of_flappy_step_partial_solve_wit_19 : flappy_step_partial_solve_wit_19.
Axiom proof_of_flappy_step_partial_solve_wit_20 : flappy_step_partial_solve_wit_20.
Axiom proof_of_flappy_step_partial_solve_wit_21 : flappy_step_partial_solve_wit_21.
Axiom proof_of_flappy_step_partial_solve_wit_22 : flappy_step_partial_solve_wit_22.
Axiom proof_of_flappy_step_partial_solve_wit_23 : flappy_step_partial_solve_wit_23.
Axiom proof_of_flappy_step_partial_solve_wit_24 : flappy_step_partial_solve_wit_24.
Axiom proof_of_flappy_step_partial_solve_wit_25 : flappy_step_partial_solve_wit_25.
Axiom proof_of_flappy_step_partial_solve_wit_26 : flappy_step_partial_solve_wit_26.
Axiom proof_of_flappy_step_partial_solve_wit_27 : flappy_step_partial_solve_wit_27.
Axiom proof_of_flappy_step_partial_solve_wit_28 : flappy_step_partial_solve_wit_28.
Axiom proof_of_flappy_step_partial_solve_wit_29 : flappy_step_partial_solve_wit_29.
Axiom proof_of_flappy_step_partial_solve_wit_30 : flappy_step_partial_solve_wit_30.
Axiom proof_of_flappy_safety_wit_1 : flappy_safety_wit_1.
Axiom proof_of_flappy_safety_wit_2 : flappy_safety_wit_2.
Axiom proof_of_flappy_safety_wit_3 : flappy_safety_wit_3.
Axiom proof_of_flappy_safety_wit_4 : flappy_safety_wit_4.
Axiom proof_of_flappy_safety_wit_5 : flappy_safety_wit_5.
Axiom proof_of_flappy_safety_wit_6 : flappy_safety_wit_6.
Axiom proof_of_flappy_safety_wit_7 : flappy_safety_wit_7.
Axiom proof_of_flappy_safety_wit_8 : flappy_safety_wit_8.
Axiom proof_of_flappy_safety_wit_9 : flappy_safety_wit_9.
Axiom proof_of_flappy_safety_wit_10 : flappy_safety_wit_10.
Axiom proof_of_flappy_safety_wit_11 : flappy_safety_wit_11.
Axiom proof_of_flappy_safety_wit_12 : flappy_safety_wit_12.
Axiom proof_of_flappy_safety_wit_13 : flappy_safety_wit_13.
Axiom proof_of_flappy_safety_wit_14 : flappy_safety_wit_14.
Axiom proof_of_flappy_safety_wit_15 : flappy_safety_wit_15.
Axiom proof_of_flappy_safety_wit_16 : flappy_safety_wit_16.
Axiom proof_of_flappy_safety_wit_17 : flappy_safety_wit_17.
Axiom proof_of_flappy_safety_wit_18 : flappy_safety_wit_18.
Axiom proof_of_flappy_safety_wit_19 : flappy_safety_wit_19.
Axiom proof_of_flappy_safety_wit_20 : flappy_safety_wit_20.
Axiom proof_of_flappy_safety_wit_21 : flappy_safety_wit_21.
Axiom proof_of_flappy_safety_wit_22 : flappy_safety_wit_22.
Axiom proof_of_flappy_safety_wit_23 : flappy_safety_wit_23.
Axiom proof_of_flappy_safety_wit_24 : flappy_safety_wit_24.
Axiom proof_of_flappy_safety_wit_25 : flappy_safety_wit_25.
Axiom proof_of_flappy_safety_wit_26 : flappy_safety_wit_26.
Axiom proof_of_flappy_safety_wit_27 : flappy_safety_wit_27.
Axiom proof_of_flappy_safety_wit_28 : flappy_safety_wit_28.
Axiom proof_of_flappy_safety_wit_29 : flappy_safety_wit_29.
Axiom proof_of_flappy_safety_wit_30 : flappy_safety_wit_30.
Axiom proof_of_flappy_safety_wit_31 : flappy_safety_wit_31.
Axiom proof_of_flappy_safety_wit_32 : flappy_safety_wit_32.
Axiom proof_of_flappy_safety_wit_33 : flappy_safety_wit_33.
Axiom proof_of_flappy_safety_wit_34 : flappy_safety_wit_34.
Axiom proof_of_flappy_safety_wit_35 : flappy_safety_wit_35.
Axiom proof_of_flappy_safety_wit_36 : flappy_safety_wit_36.
Axiom proof_of_flappy_safety_wit_37 : flappy_safety_wit_37.
Axiom proof_of_flappy_safety_wit_38 : flappy_safety_wit_38.
Axiom proof_of_flappy_safety_wit_39 : flappy_safety_wit_39.
Axiom proof_of_flappy_safety_wit_40 : flappy_safety_wit_40.
Axiom proof_of_flappy_entail_wit_1 : flappy_entail_wit_1.
Axiom proof_of_flappy_entail_wit_2 : flappy_entail_wit_2.
Axiom proof_of_flappy_entail_wit_3 : flappy_entail_wit_3.
Axiom proof_of_flappy_entail_wit_4_1 : flappy_entail_wit_4_1.
Axiom proof_of_flappy_entail_wit_4_2 : flappy_entail_wit_4_2.
Axiom proof_of_flappy_entail_wit_4_3 : flappy_entail_wit_4_3.
Axiom proof_of_flappy_entail_wit_4_4 : flappy_entail_wit_4_4.
Axiom proof_of_flappy_return_wit_1 : flappy_return_wit_1.
Axiom proof_of_flappy_return_wit_2 : flappy_return_wit_2.
Axiom proof_of_flappy_return_wit_3 : flappy_return_wit_3.
Axiom proof_of_flappy_return_wit_4 : flappy_return_wit_4.
Axiom proof_of_flappy_partial_solve_wit_1 : flappy_partial_solve_wit_1.
Axiom proof_of_flappy_partial_solve_wit_2 : flappy_partial_solve_wit_2.
Axiom proof_of_flappy_partial_solve_wit_3 : flappy_partial_solve_wit_3.
Axiom proof_of_flappy_partial_solve_wit_4 : flappy_partial_solve_wit_4.
Axiom proof_of_flappy_partial_solve_wit_5 : flappy_partial_solve_wit_5.
Axiom proof_of_flappy_partial_solve_wit_6 : flappy_partial_solve_wit_6.
Axiom proof_of_flappy_partial_solve_wit_7 : flappy_partial_solve_wit_7.
Axiom proof_of_flappy_partial_solve_wit_8 : flappy_partial_solve_wit_8.
Axiom proof_of_flappy_partial_solve_wit_9 : flappy_partial_solve_wit_9.
Axiom proof_of_flappy_partial_solve_wit_10 : flappy_partial_solve_wit_10.
Axiom proof_of_flappy_partial_solve_wit_11_pure : flappy_partial_solve_wit_11_pure.
Axiom proof_of_flappy_partial_solve_wit_11 : flappy_partial_solve_wit_11.
Axiom proof_of_flappy_partial_solve_wit_12_pure : flappy_partial_solve_wit_12_pure.
Axiom proof_of_flappy_partial_solve_wit_12 : flappy_partial_solve_wit_12.

End VC_Correct.
