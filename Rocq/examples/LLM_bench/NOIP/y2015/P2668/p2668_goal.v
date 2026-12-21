From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2015.P2668 Require Import p2668_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2015.P2668 Require Import p2668_c_program_spec.
Import p2668_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2015.P2668.p2668_lib.
Local Open Scope sac_scope.

(*----- Function cards_solve -----*)

Definition cards_solve_safety_wit_1 :=
forall (h: (@list Z)) (c: Z)  (PreH1 : (hand h )),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_2 :=
forall (h: (@list Z)) (c: Z)  (PreH1 : (hand h )),
  ((( &( "scanned" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_3 :=
forall (h: (@list Z)) (c: Z) (scanned: Z) (best: Z)  (PreH1 : (hand h )) (PreH2 : (0 <= scanned)) (PreH3 : (scanned <= 15)) (PreH4 : (best = (prefix_count (h) (scanned)))),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "scanned" ) )) # Int  |-> scanned)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (15 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 15) ”
.

Definition cards_solve_safety_wit_4 :=
(
forall (h: (@list Z)) (c: Z) (scanned: Z) (best: Z)  (PreH1 : (scanned < 15)) (PreH2 : (hand h )) (PreH3 : (0 <= scanned)) (PreH4 : (scanned <= 15)) (PreH5 : (best = (prefix_count (h) (scanned)))),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "scanned" ) )) # Int  |-> scanned)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((best + (Znth scanned h 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (best + (Znth scanned h 0) )) ”
) \/
(
forall (h: (@list Z)) (c: Z) (scanned: Z) (best: Z)  (PreH1 : (scanned < 15)) (PreH2 : (hand h )) (PreH3 : (0 <= scanned)) (PreH4 : (scanned <= 15)) (PreH5 : (best = (prefix_count (h) (scanned)))),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "scanned" ) )) # Int  |-> scanned)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((best + (Znth scanned h 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (best + (Znth scanned h 0) )) ”
).

Definition cards_solve_safety_wit_4_split_goal_1 :=
forall (h: (@list Z)) (c: Z) (scanned: Z) (best: Z)  (PreH1 : (scanned < 15)) (PreH2 : (hand h )) (PreH3 : (0 <= scanned)) (PreH4 : (scanned <= 15)) (PreH5 : (best = (prefix_count (h) (scanned)))),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "scanned" ) )) # Int  |-> scanned)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((best + (Znth scanned h 0) ) <= INT_MAX) ”
.

Definition cards_solve_safety_wit_4_split_goal_2 :=
forall (h: (@list Z)) (c: Z) (scanned: Z) (best: Z)  (PreH1 : (scanned < 15)) (PreH2 : (hand h )) (PreH3 : (0 <= scanned)) (PreH4 : (scanned <= 15)) (PreH5 : (best = (prefix_count (h) (scanned)))),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "scanned" ) )) # Int  |-> scanned)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= (best + (Znth scanned h 0) )) ”
.

Definition cards_solve_safety_wit_5 :=
forall (h: (@list Z)) (c: Z) (scanned: Z) (best: Z)  (PreH1 : (scanned < 15)) (PreH2 : (hand h )) (PreH3 : (0 <= scanned)) (PreH4 : (scanned <= 15)) (PreH5 : (best = (prefix_count (h) (scanned)))),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "scanned" ) )) # Int  |-> scanned)
  **  ((( &( "best" ) )) # Int  |-> (best + (Znth scanned h 0) ))
|--
  “ ((scanned + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scanned + 1 )) ”
.

Definition cards_solve_safety_wit_6 :=
forall (h: (@list Z)) (c: Z) (scanned: Z) (best: Z)  (PreH1 : (scanned < 15)) (PreH2 : (hand h )) (PreH3 : (0 <= scanned)) (PreH4 : (scanned <= 15)) (PreH5 : (best = (prefix_count (h) (scanned)))),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "scanned" ) )) # Int  |-> scanned)
  **  ((( &( "best" ) )) # Int  |-> (best + (Znth scanned h 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_7 :=
forall (h: (@list Z)) (c: Z) (scanned: Z) (best: Z)  (PreH1 : (scanned >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= scanned)) (PreH4 : (scanned <= 15)) (PreH5 : (best = (prefix_count (h) (scanned)))),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_8 :=
forall (h: (@list Z)) (c: Z) (scanned: Z) (best: Z)  (PreH1 : (best = 0)) (PreH2 : (scanned >= 15)) (PreH3 : (hand h )) (PreH4 : (0 <= scanned)) (PreH5 : (scanned <= 15)) (PreH6 : (best = (prefix_count (h) (scanned)))),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_9 :=
forall (h: (@list Z)) (c: Z) (scanned: Z) (best: Z)  (PreH1 : (best <> 0)) (PreH2 : (scanned >= 15)) (PreH3 : (hand h )) (PreH4 : (0 <= scanned)) (PreH5 : (scanned <= 15)) (PreH6 : (best = (prefix_count (h) (scanned)))),
  ((( &( "pivot" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_10 :=
forall (h: (@list Z)) (c: Z) (best: Z) (pivot: Z)  (PreH1 : (hand h )) (PreH2 : (best = (prefix_count (h) (15)))) (PreH3 : (best <> 0)) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : ((prefix_count (h) (pivot)) = 0)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (14 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 14) ”
.

Definition cards_solve_safety_wit_11 :=
forall (h: (@list Z)) (c: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot < 14)) (PreH2 : (hand h )) (PreH3 : (best = (prefix_count (h) (15)))) (PreH4 : (best <> 0)) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : ((prefix_count (h) (pivot)) = 0)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_12 :=
forall (h: (@list Z)) (c: Z) (best: Z) (pivot: Z)  (PreH1 : ((Znth pivot h 0) = 0)) (PreH2 : (pivot < 14)) (PreH3 : (hand h )) (PreH4 : (best = (prefix_count (h) (15)))) (PreH5 : (best <> 0)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : ((prefix_count (h) (pivot)) = 0)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((pivot + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot + 1 )) ”
.

Definition cards_solve_safety_wit_13 :=
forall (h: (@list Z)) (c: Z) (best: Z) (pivot: Z)  (PreH1 : ((Znth pivot h 0) = 0)) (PreH2 : (pivot < 14)) (PreH3 : (hand h )) (PreH4 : (best = (prefix_count (h) (15)))) (PreH5 : (best <> 0)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : ((prefix_count (h) (pivot)) = 0)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_14 :=
forall (h: (@list Z)) (c: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot >= 14)) (PreH2 : (hand h )) (PreH3 : (best = (prefix_count (h) (15)))) (PreH4 : (best <> 0)) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : ((prefix_count (h) (pivot)) = 0)),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_15 :=
forall (h: (@list Z)) (c: Z) (best: Z) (pivot: Z)  (PreH1 : ((Znth pivot h 0) <> 0)) (PreH2 : (pivot < 14)) (PreH3 : (hand h )) (PreH4 : (best = (prefix_count (h) (15)))) (PreH5 : (best <> 0)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : ((prefix_count (h) (pivot)) = 0)),
  ((( &( "count" ) )) # Int  |->_)
  **  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_16 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (hand h )) (PreH2 : (best_after_rank_groups h pivot best count )) (PreH3 : (0 <= pivot)) (PreH4 : (pivot <= 14)) (PreH5 : (1 <= count)) (PreH6 : (count <= 5)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition cards_solve_safety_wit_17 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <= 4)) (PreH2 : (hand h )) (PreH3 : (best_after_rank_groups h pivot best count )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (1 <= count)) (PreH7 : (count <= 5)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (13 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 13) ”
.

Definition cards_solve_safety_wit_18 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot >= 13)) (PreH2 : (count <= 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_19 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot < 13)) (PreH2 : (count <= 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cards_solve_safety_wit_20 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot < 13)) (PreH2 : (count <= 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cards_solve_safety_wit_21 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot < 13)) (PreH2 : (count <= 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_22 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot < 13)) (PreH2 : (count <= 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_23 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot < 13)) (PreH2 : (count <= 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_24 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count = 1)) (PreH2 : (pivot >= 13)) (PreH3 : (count <= 4)) (PreH4 : (hand h )) (PreH5 : (best_after_rank_groups h pivot best count )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cards_solve_safety_wit_25 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count = 1)) (PreH2 : (pivot >= 13)) (PreH3 : (count <= 4)) (PreH4 : (hand h )) (PreH5 : (best_after_rank_groups h pivot best count )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cards_solve_safety_wit_26 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count = 1)) (PreH2 : (pivot >= 13)) (PreH3 : (count <= 4)) (PreH4 : (hand h )) (PreH5 : (best_after_rank_groups h pivot best count )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_27 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count = 1)) (PreH2 : (pivot >= 13)) (PreH3 : (count <= 4)) (PreH4 : (hand h )) (PreH5 : (best_after_rank_groups h pivot best count )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_28 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count = 1)) (PreH2 : (pivot >= 13)) (PreH3 : (count <= 4)) (PreH4 : (hand h )) (PreH5 : (best_after_rank_groups h pivot best count )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_29 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (pivot < 13)) (PreH6 : (count <= 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition cards_solve_safety_wit_30 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (pivot < 13)) (PreH6 : (count <= 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_31 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (count = 1)) (PreH6 : (pivot >= 13)) (PreH7 : (count <= 4)) (PreH8 : (hand h )) (PreH9 : (best_after_rank_groups h pivot best count )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (1 <= count)) (PreH13 : (count <= 5)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition cards_solve_safety_wit_32 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (count = 1)) (PreH6 : (pivot >= 13)) (PreH7 : (count <= 4)) (PreH8 : (hand h )) (PreH9 : (best_after_rank_groups h pivot best count )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (1 <= count)) (PreH13 : (count <= 5)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_33 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (pivot < 13)) (PreH6 : (count <= 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition cards_solve_safety_wit_34 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (pivot < 13)) (PreH6 : (count <= 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_35 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (count = 1)) (PreH6 : (pivot >= 13)) (PreH7 : (count <= 4)) (PreH8 : (hand h )) (PreH9 : (best_after_rank_groups h pivot best count )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (1 <= count)) (PreH13 : (count <= 5)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition cards_solve_safety_wit_36 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (count = 1)) (PreH6 : (pivot >= 13)) (PreH7 : (count <= 4)) (PreH8 : (hand h )) (PreH9 : (best_after_rank_groups h pivot best count )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (1 <= count)) (PreH13 : (count <= 5)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_37 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <> 1)) (PreH2 : (pivot >= 13)) (PreH3 : (count <= 4)) (PreH4 : (hand h )) (PreH5 : (best_after_rank_groups h pivot best count )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 5)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition cards_solve_safety_wit_38 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <> 1)) (PreH2 : (pivot >= 13)) (PreH3 : (count <= 4)) (PreH4 : (hand h )) (PreH5 : (best_after_rank_groups h pivot best count )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 5)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_39 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count > 4)) (PreH2 : (hand h )) (PreH3 : (best_after_rank_groups h pivot best count )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (1 <= count)) (PreH7 : (count <= 5)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (13 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 13) ”
.

Definition cards_solve_safety_wit_40 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = 13)) (PreH2 : (count > 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cards_solve_safety_wit_41 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = 13)) (PreH2 : (count > 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cards_solve_safety_wit_42 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = 13)) (PreH2 : (count > 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (13 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 13) ”
.

Definition cards_solve_safety_wit_43 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = 13)) (PreH2 : (count > 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (14 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 14) ”
.

Definition cards_solve_safety_wit_44 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = 13)) (PreH2 : (count > 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_45 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = 13)) (PreH2 : (count > 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_46 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = 13)) (PreH2 : (count > 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_47 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = 13)) (PreH2 : (count > 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_48 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h 13 14 1 (-1) (-1) 0 retval )) (PreH5 : (pivot = 13)) (PreH6 : (count > 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  ((( &( "count" ) )) # Int  |->_)
  **  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_49 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h 13 14 1 (-1) (-1) 0 retval )) (PreH5 : (pivot = 13)) (PreH6 : (count > 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  ((( &( "count" ) )) # Int  |->_)
  **  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_50 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> 13)) (PreH2 : (count > 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_51 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (hand h )) (PreH2 : (best_after_run_prefix h pivot best count 0 0 )) (PreH3 : (0 <= pivot)) (PreH4 : (pivot <= 14)) (PreH5 : (1 <= count)) (PreH6 : (count <= 4)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition cards_solve_safety_wit_52 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <= 3)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count 0 0 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (1 <= count)) (PreH7 : (count <= 4)),
  ((( &( "minimum_length" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition cards_solve_safety_wit_53 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <= 3)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count 0 0 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (1 <= count)) (PreH7 : (count <= 4)),
  ((( &( "minimum_length" ) )) # Int  |-> 5)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition cards_solve_safety_wit_54 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count = 2)) (PreH2 : (count <= 3)) (PreH3 : (hand h )) (PreH4 : (best_after_run_prefix h pivot best count 0 0 )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 4)),
  ((( &( "minimum_length" ) )) # Int  |-> 5)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition cards_solve_safety_wit_55 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count = 2)) (PreH2 : (count <= 3)) (PreH3 : (hand h )) (PreH4 : (best_after_run_prefix h pivot best count 0 0 )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 4)),
  ((( &( "minimum_length" ) )) # Int  |-> 3)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition cards_solve_safety_wit_56 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <> 2)) (PreH2 : (count <= 3)) (PreH3 : (hand h )) (PreH4 : (best_after_run_prefix h pivot best count 0 0 )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 4)),
  ((( &( "minimum_length" ) )) # Int  |-> 5)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition cards_solve_safety_wit_57 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count = 3)) (PreH2 : (count = 2)) (PreH3 : (count <= 3)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count 0 0 )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 4)),
  ((( &( "minimum_length" ) )) # Int  |-> 3)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ False ”
.

Definition cards_solve_safety_wit_58 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count = 3)) (PreH2 : (count <> 2)) (PreH3 : (count <= 3)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count 0 0 )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 4)),
  ((( &( "minimum_length" ) )) # Int  |-> 5)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition cards_solve_safety_wit_59 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count = 3)) (PreH2 : (count <> 2)) (PreH3 : (count <= 3)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count 0 0 )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 4)),
  ((( &( "first_rank" ) )) # Int  |->_)
  **  ((( &( "minimum_length" ) )) # Int  |-> 2)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_60 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <> 3)) (PreH2 : (count = 2)) (PreH3 : (count <= 3)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count 0 0 )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 4)),
  ((( &( "first_rank" ) )) # Int  |->_)
  **  ((( &( "minimum_length" ) )) # Int  |-> 3)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_61 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <> 3)) (PreH2 : (count <> 2)) (PreH3 : (count <= 3)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count 0 0 )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 4)),
  ((( &( "first_rank" ) )) # Int  |->_)
  **  ((( &( "minimum_length" ) )) # Int  |-> 5)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_62 :=
forall (h: (@list Z)) (c: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (hand h )) (PreH2 : (best_after_run_prefix h pivot best count first_rank 0 )) (PreH3 : (minimum_length = (minimum_run_length (count)))) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3)) (PreH8 : (2 <= minimum_length)) (PreH9 : (minimum_length <= 5)) (PreH10 : (0 <= first_rank)) (PreH11 : (first_rank <= 12)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ (12 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 12) ”
.

Definition cards_solve_safety_wit_63 :=
forall (h: (@list Z)) (c: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank < 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank 0 )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank <= 12)),
  ((( &( "last_rank" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ (((first_rank + minimum_length ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((first_rank + minimum_length ) - 1 )) ”
.

Definition cards_solve_safety_wit_64 :=
forall (h: (@list Z)) (c: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank < 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank 0 )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank <= 12)),
  ((( &( "last_rank" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ ((first_rank + minimum_length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first_rank + minimum_length )) ”
.

Definition cards_solve_safety_wit_65 :=
forall (h: (@list Z)) (c: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank < 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank 0 )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank <= 12)),
  ((( &( "last_rank" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_66 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (hand h )) (PreH2 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH3 : (minimum_length = (minimum_run_length (count)))) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (1 <= count)) (PreH7 : (count <= 3)) (PreH8 : (2 <= minimum_length)) (PreH9 : (minimum_length <= 5)) (PreH10 : (0 <= first_rank)) (PreH11 : (first_rank < 12)) (PreH12 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH13 : (last_rank <= 15)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ (12 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 12) ”
.

Definition cards_solve_safety_wit_67 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (pivot <= last_rank)) (PreH2 : (first_rank <= pivot)) (PreH3 : (last_rank < 12)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH6 : (minimum_length = (minimum_run_length (count)))) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (1 <= count)) (PreH10 : (count <= 3)) (PreH11 : (2 <= minimum_length)) (PreH12 : (minimum_length <= 5)) (PreH13 : (0 <= first_rank)) (PreH14 : (first_rank < 12)) (PreH15 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH16 : (last_rank <= 15)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cards_solve_safety_wit_68 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (pivot <= last_rank)) (PreH2 : (first_rank <= pivot)) (PreH3 : (last_rank < 12)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH6 : (minimum_length = (minimum_run_length (count)))) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (1 <= count)) (PreH10 : (count <= 3)) (PreH11 : (2 <= minimum_length)) (PreH12 : (minimum_length <= 5)) (PreH13 : (0 <= first_rank)) (PreH14 : (first_rank < 12)) (PreH15 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH16 : (last_rank <= 15)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cards_solve_safety_wit_69 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (pivot <= last_rank)) (PreH2 : (first_rank <= pivot)) (PreH3 : (last_rank < 12)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH6 : (minimum_length = (minimum_run_length (count)))) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (1 <= count)) (PreH10 : (count <= 3)) (PreH11 : (2 <= minimum_length)) (PreH12 : (minimum_length <= 5)) (PreH13 : (0 <= first_rank)) (PreH14 : (first_rank < 12)) (PreH15 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH16 : (last_rank <= 15)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_70 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (pivot <= last_rank)) (PreH2 : (first_rank <= pivot)) (PreH3 : (last_rank < 12)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH6 : (minimum_length = (minimum_run_length (count)))) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (1 <= count)) (PreH10 : (count <= 3)) (PreH11 : (2 <= minimum_length)) (PreH12 : (minimum_length <= 5)) (PreH13 : (0 <= first_rank)) (PreH14 : (first_rank < 12)) (PreH15 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH16 : (last_rank <= 15)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_71 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (pivot <= last_rank)) (PreH2 : (first_rank <= pivot)) (PreH3 : (last_rank < 12)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH6 : (minimum_length = (minimum_run_length (count)))) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (1 <= count)) (PreH10 : (count <= 3)) (PreH11 : (2 <= minimum_length)) (PreH12 : (minimum_length <= 5)) (PreH13 : (0 <= first_rank)) (PreH14 : (first_rank < 12)) (PreH15 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH16 : (last_rank <= 15)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_72 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h first_rank last_rank count (-1) (-1) 0 retval )) (PreH5 : (pivot <= last_rank)) (PreH6 : (first_rank <= pivot)) (PreH7 : (last_rank < 12)) (PreH8 : (hand h )) (PreH9 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH10 : (minimum_length = (minimum_run_length (count)))) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (1 <= count)) (PreH14 : (count <= 3)) (PreH15 : (2 <= minimum_length)) (PreH16 : (minimum_length <= 5)) (PreH17 : (0 <= first_rank)) (PreH18 : (first_rank < 12)) (PreH19 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH20 : (last_rank <= 15)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ ((last_rank + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_rank + 1 )) ”
.

Definition cards_solve_safety_wit_73 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h first_rank last_rank count (-1) (-1) 0 retval )) (PreH5 : (pivot <= last_rank)) (PreH6 : (first_rank <= pivot)) (PreH7 : (last_rank < 12)) (PreH8 : (hand h )) (PreH9 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH10 : (minimum_length = (minimum_run_length (count)))) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (1 <= count)) (PreH14 : (count <= 3)) (PreH15 : (2 <= minimum_length)) (PreH16 : (minimum_length <= 5)) (PreH17 : (0 <= first_rank)) (PreH18 : (first_rank < 12)) (PreH19 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH20 : (last_rank <= 15)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_74 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h first_rank last_rank count (-1) (-1) 0 retval )) (PreH5 : (pivot <= last_rank)) (PreH6 : (first_rank <= pivot)) (PreH7 : (last_rank < 12)) (PreH8 : (hand h )) (PreH9 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH10 : (minimum_length = (minimum_run_length (count)))) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (1 <= count)) (PreH14 : (count <= 3)) (PreH15 : (2 <= minimum_length)) (PreH16 : (minimum_length <= 5)) (PreH17 : (0 <= first_rank)) (PreH18 : (first_rank < 12)) (PreH19 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH20 : (last_rank <= 15)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ ((last_rank + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_rank + 1 )) ”
.

Definition cards_solve_safety_wit_75 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h first_rank last_rank count (-1) (-1) 0 retval )) (PreH5 : (pivot <= last_rank)) (PreH6 : (first_rank <= pivot)) (PreH7 : (last_rank < 12)) (PreH8 : (hand h )) (PreH9 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH10 : (minimum_length = (minimum_run_length (count)))) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (1 <= count)) (PreH14 : (count <= 3)) (PreH15 : (2 <= minimum_length)) (PreH16 : (minimum_length <= 5)) (PreH17 : (0 <= first_rank)) (PreH18 : (first_rank < 12)) (PreH19 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH20 : (last_rank <= 15)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_76 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank > pivot)) (PreH2 : (last_rank < 12)) (PreH3 : (hand h )) (PreH4 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH5 : (minimum_length = (minimum_run_length (count)))) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 3)) (PreH10 : (2 <= minimum_length)) (PreH11 : (minimum_length <= 5)) (PreH12 : (0 <= first_rank)) (PreH13 : (first_rank < 12)) (PreH14 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH15 : (last_rank <= 15)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ ((last_rank + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_rank + 1 )) ”
.

Definition cards_solve_safety_wit_77 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank > pivot)) (PreH2 : (last_rank < 12)) (PreH3 : (hand h )) (PreH4 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH5 : (minimum_length = (minimum_run_length (count)))) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 3)) (PreH10 : (2 <= minimum_length)) (PreH11 : (minimum_length <= 5)) (PreH12 : (0 <= first_rank)) (PreH13 : (first_rank < 12)) (PreH14 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH15 : (last_rank <= 15)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_78 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (pivot > last_rank)) (PreH2 : (first_rank <= pivot)) (PreH3 : (last_rank < 12)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH6 : (minimum_length = (minimum_run_length (count)))) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (1 <= count)) (PreH10 : (count <= 3)) (PreH11 : (2 <= minimum_length)) (PreH12 : (minimum_length <= 5)) (PreH13 : (0 <= first_rank)) (PreH14 : (first_rank < 12)) (PreH15 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH16 : (last_rank <= 15)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ ((last_rank + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last_rank + 1 )) ”
.

Definition cards_solve_safety_wit_79 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (pivot > last_rank)) (PreH2 : (first_rank <= pivot)) (PreH3 : (last_rank < 12)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH6 : (minimum_length = (minimum_run_length (count)))) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (1 <= count)) (PreH10 : (count <= 3)) (PreH11 : (2 <= minimum_length)) (PreH12 : (minimum_length <= 5)) (PreH13 : (0 <= first_rank)) (PreH14 : (first_rank < 12)) (PreH15 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH16 : (last_rank <= 15)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_80 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (last_rank >= 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank < 12)) (PreH13 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH14 : (last_rank <= 15)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ ((first_rank + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first_rank + 1 )) ”
.

Definition cards_solve_safety_wit_81 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (last_rank >= 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank < 12)) (PreH13 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH14 : (last_rank <= 15)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "last_rank" ) )) # Int  |-> last_rank)
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_82 :=
forall (h: (@list Z)) (c: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank >= 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank 0 )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank <= 12)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition cards_solve_safety_wit_83 :=
forall (h: (@list Z)) (c: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank >= 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank 0 )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank <= 12)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "first_rank" ) )) # Int  |-> first_rank)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "minimum_length" ) )) # Int  |-> minimum_length)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_84 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count > 3)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count 0 0 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (1 <= count)) (PreH7 : (count <= 4)),
  ((( &( "body_rank" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_85 :=
forall (h: (@list Z)) (c: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (hand h )) (PreH2 : (best_after_triple_prefix h pivot best body_rank 0 1 )) (PreH3 : (0 <= pivot)) (PreH4 : (pivot <= 14)) (PreH5 : (0 <= body_rank)) (PreH6 : (body_rank <= 13)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (13 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 13) ”
.

Definition cards_solve_safety_wit_86 :=
forall (h: (@list Z)) (c: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (body_rank < 13)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank 0 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank <= 13)),
  ((( &( "attachment" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_87 :=
forall (h: (@list Z)) (c: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (hand h )) (PreH2 : (best_after_triple_prefix h pivot best body_rank attachment 1 )) (PreH3 : (0 <= pivot)) (PreH4 : (pivot <= 14)) (PreH5 : (0 <= body_rank)) (PreH6 : (body_rank < 13)) (PreH7 : (0 <= attachment)) (PreH8 : (attachment <= 15)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (15 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 15) ”
.

Definition cards_solve_safety_wit_88 :=
forall (h: (@list Z)) (c: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment < 15)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank attachment 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= attachment)) (PreH9 : (attachment <= 15)),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_89 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (hand h )) (PreH2 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH3 : (0 <= pivot)) (PreH4 : (pivot <= 14)) (PreH5 : (0 <= body_rank)) (PreH6 : (body_rank < 13)) (PreH7 : (0 <= attachment)) (PreH8 : (attachment < 15)) (PreH9 : (1 <= width)) (PreH10 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition cards_solve_safety_wit_90 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment <> body_rank)) (PreH2 : (width <= 2)) (PreH3 : (hand h )) (PreH4 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (0 <= body_rank)) (PreH8 : (body_rank < 13)) (PreH9 : (0 <= attachment)) (PreH10 : (attachment < 15)) (PreH11 : (1 <= width)) (PreH12 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_91 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (width <> 1)) (PreH2 : (attachment <> body_rank)) (PreH3 : (width <= 2)) (PreH4 : (hand h )) (PreH5 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (0 <= body_rank)) (PreH9 : (body_rank < 13)) (PreH10 : (0 <= attachment)) (PreH11 : (attachment < 15)) (PreH12 : (1 <= width)) (PreH13 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (13 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 13) ”
.

Definition cards_solve_safety_wit_92 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (attachment < 13)) (PreH4 : (width <> 1)) (PreH5 : (attachment <> body_rank)) (PreH6 : (width <= 2)) (PreH7 : (hand h )) (PreH8 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (0 <= body_rank)) (PreH12 : (body_rank < 13)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment < 15)) (PreH15 : (1 <= width)) (PreH16 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cards_solve_safety_wit_93 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (attachment < 13)) (PreH4 : (width <> 1)) (PreH5 : (attachment <> body_rank)) (PreH6 : (width <= 2)) (PreH7 : (hand h )) (PreH8 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (0 <= body_rank)) (PreH12 : (body_rank < 13)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment < 15)) (PreH15 : (1 <= width)) (PreH16 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition cards_solve_safety_wit_94 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (attachment < 13)) (PreH4 : (width <> 1)) (PreH5 : (attachment <> body_rank)) (PreH6 : (width <= 2)) (PreH7 : (hand h )) (PreH8 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (0 <= body_rank)) (PreH12 : (body_rank < 13)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment < 15)) (PreH15 : (1 <= width)) (PreH16 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_95 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (width = 1)) (PreH4 : (attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= attachment)) (PreH13 : (attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cards_solve_safety_wit_96 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (width = 1)) (PreH4 : (attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= attachment)) (PreH13 : (attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition cards_solve_safety_wit_97 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (width = 1)) (PreH4 : (attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= attachment)) (PreH13 : (attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_98 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = body_rank)) (PreH2 : (width = 1)) (PreH3 : (attachment <> body_rank)) (PreH4 : (width <= 2)) (PreH5 : (hand h )) (PreH6 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (0 <= body_rank)) (PreH10 : (body_rank < 13)) (PreH11 : (0 <= attachment)) (PreH12 : (attachment < 15)) (PreH13 : (1 <= width)) (PreH14 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cards_solve_safety_wit_99 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = body_rank)) (PreH2 : (width = 1)) (PreH3 : (attachment <> body_rank)) (PreH4 : (width <= 2)) (PreH5 : (hand h )) (PreH6 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (0 <= body_rank)) (PreH10 : (body_rank < 13)) (PreH11 : (0 <= attachment)) (PreH12 : (attachment < 15)) (PreH13 : (1 <= width)) (PreH14 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition cards_solve_safety_wit_100 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = body_rank)) (PreH2 : (width = 1)) (PreH3 : (attachment <> body_rank)) (PreH4 : (width <= 2)) (PreH5 : (hand h )) (PreH6 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (0 <= body_rank)) (PreH10 : (body_rank < 13)) (PreH11 : (0 <= attachment)) (PreH12 : (attachment < 15)) (PreH13 : (1 <= width)) (PreH14 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_101 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = body_rank)) (PreH2 : (attachment < 13)) (PreH3 : (width <> 1)) (PreH4 : (attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= attachment)) (PreH13 : (attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition cards_solve_safety_wit_102 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = body_rank)) (PreH2 : (attachment < 13)) (PreH3 : (width <> 1)) (PreH4 : (attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= attachment)) (PreH13 : (attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition cards_solve_safety_wit_103 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = body_rank)) (PreH2 : (attachment < 13)) (PreH3 : (width <> 1)) (PreH4 : (attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= attachment)) (PreH13 : (attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_104 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= attachment)) (PreH18 : (attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_105 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= attachment)) (PreH18 : (attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_106 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_107 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_108 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment < 15)) (PreH17 : (1 <= width)) (PreH18 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_109 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment < 15)) (PreH17 : (1 <= width)) (PreH18 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_110 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_111 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_112 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= attachment)) (PreH18 : (attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_113 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= attachment)) (PreH18 : (attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_114 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_115 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_116 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment < 15)) (PreH17 : (1 <= width)) (PreH18 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_117 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment < 15)) (PreH17 : (1 <= width)) (PreH18 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_118 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_119 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_120 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment >= 13)) (PreH2 : (width <> 1)) (PreH3 : (attachment <> body_rank)) (PreH4 : (width <= 2)) (PreH5 : (hand h )) (PreH6 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (0 <= body_rank)) (PreH10 : (body_rank < 13)) (PreH11 : (0 <= attachment)) (PreH12 : (attachment < 15)) (PreH13 : (1 <= width)) (PreH14 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_121 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment >= 13)) (PreH2 : (width <> 1)) (PreH3 : (attachment <> body_rank)) (PreH4 : (width <= 2)) (PreH5 : (hand h )) (PreH6 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (0 <= body_rank)) (PreH10 : (body_rank < 13)) (PreH11 : (0 <= attachment)) (PreH12 : (attachment < 15)) (PreH13 : (1 <= width)) (PreH14 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_122 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment = body_rank)) (PreH2 : (width <= 2)) (PreH3 : (hand h )) (PreH4 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (0 <= body_rank)) (PreH8 : (body_rank < 13)) (PreH9 : (0 <= attachment)) (PreH10 : (attachment < 15)) (PreH11 : (1 <= width)) (PreH12 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_123 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment = body_rank)) (PreH2 : (width <= 2)) (PreH3 : (hand h )) (PreH4 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (0 <= body_rank)) (PreH8 : (body_rank < 13)) (PreH9 : (0 <= attachment)) (PreH10 : (attachment < 15)) (PreH11 : (1 <= width)) (PreH12 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_124 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (attachment < 13)) (PreH4 : (width <> 1)) (PreH5 : (attachment <> body_rank)) (PreH6 : (width <= 2)) (PreH7 : (hand h )) (PreH8 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (0 <= body_rank)) (PreH12 : (body_rank < 13)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment < 15)) (PreH15 : (1 <= width)) (PreH16 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_125 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (attachment < 13)) (PreH4 : (width <> 1)) (PreH5 : (attachment <> body_rank)) (PreH6 : (width <= 2)) (PreH7 : (hand h )) (PreH8 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (0 <= body_rank)) (PreH12 : (body_rank < 13)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment < 15)) (PreH15 : (1 <= width)) (PreH16 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_126 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (width = 1)) (PreH4 : (attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= attachment)) (PreH13 : (attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_127 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (width = 1)) (PreH4 : (attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= attachment)) (PreH13 : (attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_128 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (width > 2)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= attachment)) (PreH9 : (attachment < 15)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((attachment + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (attachment + 1 )) ”
.

Definition cards_solve_safety_wit_129 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (width > 2)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= attachment)) (PreH9 : (attachment < 15)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "attachment" ) )) # Int  |-> attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_130 :=
forall (h: (@list Z)) (c: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment >= 15)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank attachment 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= attachment)) (PreH9 : (attachment <= 15)),
  ((( &( "first_attachment" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_solve_safety_wit_131 :=
forall (h: (@list Z)) (c: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (hand h )) (PreH2 : (best_after_quad_prefix h pivot best body_rank first_attachment 0 1 )) (PreH3 : (0 <= pivot)) (PreH4 : (pivot <= 14)) (PreH5 : (0 <= body_rank)) (PreH6 : (body_rank < 13)) (PreH7 : (0 <= first_attachment)) (PreH8 : (first_attachment <= 15)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (15 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 15) ”
.

Definition cards_solve_safety_wit_132 :=
forall (h: (@list Z)) (c: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (hand h )) (PreH2 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment 1 )) (PreH3 : (0 <= pivot)) (PreH4 : (pivot <= 14)) (PreH5 : (0 <= body_rank)) (PreH6 : (body_rank < 13)) (PreH7 : (0 <= first_attachment)) (PreH8 : (first_attachment < 15)) (PreH9 : (first_attachment <= second_attachment)) (PreH10 : (second_attachment <= 15)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (15 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 15) ”
.

Definition cards_solve_safety_wit_133 :=
forall (h: (@list Z)) (c: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment < 15)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment < 15)) (PreH10 : (first_attachment <= second_attachment)) (PreH11 : (second_attachment <= 15)),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_134 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (hand h )) (PreH2 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH3 : (0 <= pivot)) (PreH4 : (pivot <= 14)) (PreH5 : (0 <= body_rank)) (PreH6 : (body_rank < 13)) (PreH7 : (0 <= first_attachment)) (PreH8 : (first_attachment < 15)) (PreH9 : (first_attachment <= second_attachment)) (PreH10 : (second_attachment < 15)) (PreH11 : (1 <= width)) (PreH12 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition cards_solve_safety_wit_135 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment <> body_rank)) (PreH2 : (first_attachment <> body_rank)) (PreH3 : (width <= 2)) (PreH4 : (hand h )) (PreH5 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (0 <= body_rank)) (PreH9 : (body_rank < 13)) (PreH10 : (0 <= first_attachment)) (PreH11 : (first_attachment < 15)) (PreH12 : (first_attachment <= second_attachment)) (PreH13 : (second_attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_136 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (width <> 1)) (PreH2 : (second_attachment <> body_rank)) (PreH3 : (first_attachment <> body_rank)) (PreH4 : (width <= 2)) (PreH5 : (hand h )) (PreH6 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (0 <= body_rank)) (PreH10 : (body_rank < 13)) (PreH11 : (0 <= first_attachment)) (PreH12 : (first_attachment < 15)) (PreH13 : (first_attachment <= second_attachment)) (PreH14 : (second_attachment < 15)) (PreH15 : (1 <= width)) (PreH16 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (13 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 13) ”
.

Definition cards_solve_safety_wit_137 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = second_attachment)) (PreH2 : (pivot <> first_attachment)) (PreH3 : (pivot <> body_rank)) (PreH4 : (second_attachment < 13)) (PreH5 : (width <> 1)) (PreH6 : (second_attachment <> body_rank)) (PreH7 : (first_attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= first_attachment)) (PreH16 : (first_attachment < 15)) (PreH17 : (first_attachment <= second_attachment)) (PreH18 : (second_attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition cards_solve_safety_wit_138 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = second_attachment)) (PreH2 : (pivot <> first_attachment)) (PreH3 : (pivot <> body_rank)) (PreH4 : (width = 1)) (PreH5 : (second_attachment <> body_rank)) (PreH6 : (first_attachment <> body_rank)) (PreH7 : (width <= 2)) (PreH8 : (hand h )) (PreH9 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (0 <= body_rank)) (PreH13 : (body_rank < 13)) (PreH14 : (0 <= first_attachment)) (PreH15 : (first_attachment < 15)) (PreH16 : (first_attachment <= second_attachment)) (PreH17 : (second_attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition cards_solve_safety_wit_139 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = body_rank)) (PreH2 : (second_attachment < 13)) (PreH3 : (width <> 1)) (PreH4 : (second_attachment <> body_rank)) (PreH5 : (first_attachment <> body_rank)) (PreH6 : (width <= 2)) (PreH7 : (hand h )) (PreH8 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (0 <= body_rank)) (PreH12 : (body_rank < 13)) (PreH13 : (0 <= first_attachment)) (PreH14 : (first_attachment < 15)) (PreH15 : (first_attachment <= second_attachment)) (PreH16 : (second_attachment < 15)) (PreH17 : (1 <= width)) (PreH18 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition cards_solve_safety_wit_140 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = body_rank)) (PreH2 : (width = 1)) (PreH3 : (second_attachment <> body_rank)) (PreH4 : (first_attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= first_attachment)) (PreH13 : (first_attachment < 15)) (PreH14 : (first_attachment <= second_attachment)) (PreH15 : (second_attachment < 15)) (PreH16 : (1 <= width)) (PreH17 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition cards_solve_safety_wit_141 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = first_attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (width = 1)) (PreH4 : (second_attachment <> body_rank)) (PreH5 : (first_attachment <> body_rank)) (PreH6 : (width <= 2)) (PreH7 : (hand h )) (PreH8 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (0 <= body_rank)) (PreH12 : (body_rank < 13)) (PreH13 : (0 <= first_attachment)) (PreH14 : (first_attachment < 15)) (PreH15 : (first_attachment <= second_attachment)) (PreH16 : (second_attachment < 15)) (PreH17 : (1 <= width)) (PreH18 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition cards_solve_safety_wit_142 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = first_attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (second_attachment < 13)) (PreH4 : (width <> 1)) (PreH5 : (second_attachment <> body_rank)) (PreH6 : (first_attachment <> body_rank)) (PreH7 : (width <= 2)) (PreH8 : (hand h )) (PreH9 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (0 <= body_rank)) (PreH13 : (body_rank < 13)) (PreH14 : (0 <= first_attachment)) (PreH15 : (first_attachment < 15)) (PreH16 : (first_attachment <= second_attachment)) (PreH17 : (second_attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition cards_solve_safety_wit_143 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (second_attachment < 13)) (PreH9 : (width <> 1)) (PreH10 : (second_attachment <> body_rank)) (PreH11 : (first_attachment <> body_rank)) (PreH12 : (width <= 2)) (PreH13 : (hand h )) (PreH14 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH15 : (0 <= pivot)) (PreH16 : (pivot <= 14)) (PreH17 : (0 <= body_rank)) (PreH18 : (body_rank < 13)) (PreH19 : (0 <= first_attachment)) (PreH20 : (first_attachment < 15)) (PreH21 : (first_attachment <= second_attachment)) (PreH22 : (second_attachment < 15)) (PreH23 : (1 <= width)) (PreH24 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_144 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (second_attachment < 13)) (PreH9 : (width <> 1)) (PreH10 : (second_attachment <> body_rank)) (PreH11 : (first_attachment <> body_rank)) (PreH12 : (width <= 2)) (PreH13 : (hand h )) (PreH14 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH15 : (0 <= pivot)) (PreH16 : (pivot <= 14)) (PreH17 : (0 <= body_rank)) (PreH18 : (body_rank < 13)) (PreH19 : (0 <= first_attachment)) (PreH20 : (first_attachment < 15)) (PreH21 : (first_attachment <= second_attachment)) (PreH22 : (second_attachment < 15)) (PreH23 : (1 <= width)) (PreH24 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_145 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (width = 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_146 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (width = 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_147 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (second_attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_148 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (second_attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_149 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (second_attachment <> body_rank)) (PreH8 : (first_attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= first_attachment)) (PreH17 : (first_attachment < 15)) (PreH18 : (first_attachment <= second_attachment)) (PreH19 : (second_attachment < 15)) (PreH20 : (1 <= width)) (PreH21 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_150 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (second_attachment <> body_rank)) (PreH8 : (first_attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= first_attachment)) (PreH17 : (first_attachment < 15)) (PreH18 : (first_attachment <= second_attachment)) (PreH19 : (second_attachment < 15)) (PreH20 : (1 <= width)) (PreH21 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_151 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_152 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_153 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (second_attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_154 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (second_attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_155 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (second_attachment < 13)) (PreH9 : (width <> 1)) (PreH10 : (second_attachment <> body_rank)) (PreH11 : (first_attachment <> body_rank)) (PreH12 : (width <= 2)) (PreH13 : (hand h )) (PreH14 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH15 : (0 <= pivot)) (PreH16 : (pivot <= 14)) (PreH17 : (0 <= body_rank)) (PreH18 : (body_rank < 13)) (PreH19 : (0 <= first_attachment)) (PreH20 : (first_attachment < 15)) (PreH21 : (first_attachment <= second_attachment)) (PreH22 : (second_attachment < 15)) (PreH23 : (1 <= width)) (PreH24 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_156 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (second_attachment < 13)) (PreH9 : (width <> 1)) (PreH10 : (second_attachment <> body_rank)) (PreH11 : (first_attachment <> body_rank)) (PreH12 : (width <= 2)) (PreH13 : (hand h )) (PreH14 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH15 : (0 <= pivot)) (PreH16 : (pivot <= 14)) (PreH17 : (0 <= body_rank)) (PreH18 : (body_rank < 13)) (PreH19 : (0 <= first_attachment)) (PreH20 : (first_attachment < 15)) (PreH21 : (first_attachment <= second_attachment)) (PreH22 : (second_attachment < 15)) (PreH23 : (1 <= width)) (PreH24 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_157 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (width = 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_158 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (width = 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_159 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (second_attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_160 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (second_attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_161 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (second_attachment <> body_rank)) (PreH8 : (first_attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= first_attachment)) (PreH17 : (first_attachment < 15)) (PreH18 : (first_attachment <= second_attachment)) (PreH19 : (second_attachment < 15)) (PreH20 : (1 <= width)) (PreH21 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_162 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (second_attachment <> body_rank)) (PreH8 : (first_attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= first_attachment)) (PreH17 : (first_attachment < 15)) (PreH18 : (first_attachment <= second_attachment)) (PreH19 : (second_attachment < 15)) (PreH20 : (1 <= width)) (PreH21 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_163 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_164 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_165 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (second_attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_166 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (second_attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (IntArray.full c 15 h )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_167 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment >= 13)) (PreH2 : (width <> 1)) (PreH3 : (second_attachment <> body_rank)) (PreH4 : (first_attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= first_attachment)) (PreH13 : (first_attachment < 15)) (PreH14 : (first_attachment <= second_attachment)) (PreH15 : (second_attachment < 15)) (PreH16 : (1 <= width)) (PreH17 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_168 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment >= 13)) (PreH2 : (width <> 1)) (PreH3 : (second_attachment <> body_rank)) (PreH4 : (first_attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= first_attachment)) (PreH13 : (first_attachment < 15)) (PreH14 : (first_attachment <= second_attachment)) (PreH15 : (second_attachment < 15)) (PreH16 : (1 <= width)) (PreH17 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_169 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (first_attachment = body_rank)) (PreH2 : (width <= 2)) (PreH3 : (hand h )) (PreH4 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (0 <= body_rank)) (PreH8 : (body_rank < 13)) (PreH9 : (0 <= first_attachment)) (PreH10 : (first_attachment < 15)) (PreH11 : (first_attachment <= second_attachment)) (PreH12 : (second_attachment < 15)) (PreH13 : (1 <= width)) (PreH14 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_170 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (first_attachment = body_rank)) (PreH2 : (width <= 2)) (PreH3 : (hand h )) (PreH4 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (0 <= body_rank)) (PreH8 : (body_rank < 13)) (PreH9 : (0 <= first_attachment)) (PreH10 : (first_attachment < 15)) (PreH11 : (first_attachment <= second_attachment)) (PreH12 : (second_attachment < 15)) (PreH13 : (1 <= width)) (PreH14 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_171 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment = body_rank)) (PreH2 : (first_attachment <> body_rank)) (PreH3 : (width <= 2)) (PreH4 : (hand h )) (PreH5 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (0 <= body_rank)) (PreH9 : (body_rank < 13)) (PreH10 : (0 <= first_attachment)) (PreH11 : (first_attachment < 15)) (PreH12 : (first_attachment <= second_attachment)) (PreH13 : (second_attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_172 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment = body_rank)) (PreH2 : (first_attachment <> body_rank)) (PreH3 : (width <= 2)) (PreH4 : (hand h )) (PreH5 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (0 <= body_rank)) (PreH9 : (body_rank < 13)) (PreH10 : (0 <= first_attachment)) (PreH11 : (first_attachment < 15)) (PreH12 : (first_attachment <= second_attachment)) (PreH13 : (second_attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_173 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> second_attachment)) (PreH2 : (pivot <> first_attachment)) (PreH3 : (pivot <> body_rank)) (PreH4 : (second_attachment < 13)) (PreH5 : (width <> 1)) (PreH6 : (second_attachment <> body_rank)) (PreH7 : (first_attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= first_attachment)) (PreH16 : (first_attachment < 15)) (PreH17 : (first_attachment <= second_attachment)) (PreH18 : (second_attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_174 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> second_attachment)) (PreH2 : (pivot <> first_attachment)) (PreH3 : (pivot <> body_rank)) (PreH4 : (second_attachment < 13)) (PreH5 : (width <> 1)) (PreH6 : (second_attachment <> body_rank)) (PreH7 : (first_attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= first_attachment)) (PreH16 : (first_attachment < 15)) (PreH17 : (first_attachment <= second_attachment)) (PreH18 : (second_attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_175 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> second_attachment)) (PreH2 : (pivot <> first_attachment)) (PreH3 : (pivot <> body_rank)) (PreH4 : (width = 1)) (PreH5 : (second_attachment <> body_rank)) (PreH6 : (first_attachment <> body_rank)) (PreH7 : (width <= 2)) (PreH8 : (hand h )) (PreH9 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (0 <= body_rank)) (PreH13 : (body_rank < 13)) (PreH14 : (0 <= first_attachment)) (PreH15 : (first_attachment < 15)) (PreH16 : (first_attachment <= second_attachment)) (PreH17 : (second_attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((width + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + 1 )) ”
.

Definition cards_solve_safety_wit_176 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> second_attachment)) (PreH2 : (pivot <> first_attachment)) (PreH3 : (pivot <> body_rank)) (PreH4 : (width = 1)) (PreH5 : (second_attachment <> body_rank)) (PreH6 : (first_attachment <> body_rank)) (PreH7 : (width <= 2)) (PreH8 : (hand h )) (PreH9 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (0 <= body_rank)) (PreH13 : (body_rank < 13)) (PreH14 : (0 <= first_attachment)) (PreH15 : (first_attachment < 15)) (PreH16 : (first_attachment <= second_attachment)) (PreH17 : (second_attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_177 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (width > 2)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment < 15)) (PreH10 : (first_attachment <= second_attachment)) (PreH11 : (second_attachment < 15)) (PreH12 : (1 <= width)) (PreH13 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((second_attachment + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (second_attachment + 1 )) ”
.

Definition cards_solve_safety_wit_178 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (width > 2)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment < 15)) (PreH10 : (first_attachment <= second_attachment)) (PreH11 : (second_attachment < 15)) (PreH12 : (1 <= width)) (PreH13 : (width <= 3)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_179 :=
forall (h: (@list Z)) (c: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment >= 15)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment < 15)) (PreH10 : (first_attachment <= second_attachment)) (PreH11 : (second_attachment <= 15)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((first_attachment + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first_attachment + 1 )) ”
.

Definition cards_solve_safety_wit_180 :=
forall (h: (@list Z)) (c: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment >= 15)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment < 15)) (PreH10 : (first_attachment <= second_attachment)) (PreH11 : (second_attachment <= 15)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "second_attachment" ) )) # Int  |-> second_attachment)
  **  ((( &( "first_attachment" ) )) # Int  |-> first_attachment)
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_safety_wit_181 :=
forall (h: (@list Z)) (c: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (first_attachment >= 15)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment 0 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment <= 15)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((body_rank + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (body_rank + 1 )) ”
.

Definition cards_solve_safety_wit_182 :=
forall (h: (@list Z)) (c: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (first_attachment >= 15)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment 0 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment <= 15)),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  (IntArray.full c 15 h )
  **  ((( &( "body_rank" ) )) # Int  |-> body_rank)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_solve_entail_wit_1 :=
(
forall (h: (@list Z)) (c: Z)  (PreH1 : (hand h )),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 15) ”
  &&  “ (0 = (prefix_count (h) (0))) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z))  (PreH1 : (hand h )),
  TT && emp 
|--
  “ (0 = (prefix_count (h) (0))) ”
  &&  emp
).

Definition cards_solve_entail_wit_1_split_goal_1 :=
forall (h: (@list Z))  (PreH1 : (hand h )),
  (0 = (prefix_count (h) (0)))
.

Definition cards_solve_entail_wit_2 :=
(
forall (h: (@list Z)) (c: Z) (scanned: Z) (best: Z)  (PreH1 : (scanned < 15)) (PreH2 : (hand h )) (PreH3 : (0 <= scanned)) (PreH4 : (scanned <= 15)) (PreH5 : (best = (prefix_count (h) (scanned)))),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= (scanned + 1 )) ”
  &&  “ ((scanned + 1 ) <= 15) ”
  &&  “ ((best + (Znth scanned h 0) ) = (prefix_count (h) ((scanned + 1 )))) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (scanned: Z) (best: Z)  (PreH1 : (scanned < 15)) (PreH2 : (hand h )) (PreH3 : (0 <= scanned)) (PreH4 : (scanned <= 15)) (PreH5 : (best = (prefix_count (h) (scanned)))),
  TT && emp 
|--
  “ ((best + (Znth scanned h 0) ) = (prefix_count (h) ((scanned + 1 )))) ”
  &&  emp
).

Definition cards_solve_entail_wit_2_split_goal_1 :=
forall (h: (@list Z)) (scanned: Z) (best: Z)  (PreH1 : (scanned < 15)) (PreH2 : (hand h )) (PreH3 : (0 <= scanned)) (PreH4 : (scanned <= 15)) (PreH5 : (best = (prefix_count (h) (scanned)))),
  ((best + (Znth scanned h 0) ) = (prefix_count (h) ((scanned + 1 ))))
.

Definition cards_solve_entail_wit_3 :=
(
forall (h: (@list Z)) (c: Z) (scanned: Z) (best: Z)  (PreH1 : (best <> 0)) (PreH2 : (scanned >= 15)) (PreH3 : (hand h )) (PreH4 : (0 <= scanned)) (PreH5 : (scanned <= 15)) (PreH6 : (best = (prefix_count (h) (scanned)))),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best = (prefix_count (h) (15))) ”
  &&  “ (best <> 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 14) ”
  &&  “ ((prefix_count (h) (0)) = 0) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (scanned: Z) (best: Z)  (PreH1 : (best <> 0)) (PreH2 : (scanned >= 15)) (PreH3 : (hand h )) (PreH4 : (0 <= scanned)) (PreH5 : (scanned <= 15)) (PreH6 : (best = (prefix_count (h) (scanned)))),
  TT && emp 
|--
  “ ((prefix_count (h) (0)) = 0) ”
  &&  “ (best = (prefix_count (h) (15))) ”
  &&  emp
).

Definition cards_solve_entail_wit_3_split_goal_1 :=
forall (h: (@list Z)) (scanned: Z) (best: Z)  (PreH1 : (best <> 0)) (PreH2 : (scanned >= 15)) (PreH3 : (hand h )) (PreH4 : (0 <= scanned)) (PreH5 : (scanned <= 15)) (PreH6 : (best = (prefix_count (h) (scanned)))),
  ((prefix_count (h) (0)) = 0)
.

Definition cards_solve_entail_wit_3_split_goal_2 :=
forall (h: (@list Z)) (scanned: Z) (best: Z)  (PreH1 : (best <> 0)) (PreH2 : (scanned >= 15)) (PreH3 : (hand h )) (PreH4 : (0 <= scanned)) (PreH5 : (scanned <= 15)) (PreH6 : (best = (prefix_count (h) (scanned)))),
  (best = (prefix_count (h) (15)))
.

Definition cards_solve_entail_wit_4 :=
(
forall (h: (@list Z)) (c: Z) (best: Z) (pivot: Z)  (PreH1 : ((Znth pivot h 0) = 0)) (PreH2 : (pivot < 14)) (PreH3 : (hand h )) (PreH4 : (best = (prefix_count (h) (15)))) (PreH5 : (best <> 0)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : ((prefix_count (h) (pivot)) = 0)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best = (prefix_count (h) (15))) ”
  &&  “ (best <> 0) ”
  &&  “ (0 <= (pivot + 1 )) ”
  &&  “ ((pivot + 1 ) <= 14) ”
  &&  “ ((prefix_count (h) ((pivot + 1 ))) = 0) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (best: Z) (pivot: Z)  (PreH1 : ((Znth pivot h 0) = 0)) (PreH2 : (pivot < 14)) (PreH3 : (hand h )) (PreH4 : (best = (prefix_count (h) (15)))) (PreH5 : (best <> 0)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : ((prefix_count (h) (pivot)) = 0)),
  TT && emp 
|--
  “ ((prefix_count (h) ((pivot + 1 ))) = 0) ”
  &&  emp
).

Definition cards_solve_entail_wit_4_split_goal_1 :=
forall (h: (@list Z)) (best: Z) (pivot: Z)  (PreH1 : ((Znth pivot h 0) = 0)) (PreH2 : (pivot < 14)) (PreH3 : (hand h )) (PreH4 : (best = (prefix_count (h) (15)))) (PreH5 : (best <> 0)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : ((prefix_count (h) (pivot)) = 0)),
  ((prefix_count (h) ((pivot + 1 ))) = 0)
.

Definition cards_solve_entail_wit_5_1 :=
(
forall (h: (@list Z)) (c: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot >= 14)) (PreH2 : (hand h )) (PreH3 : (best = (prefix_count (h) (15)))) (PreH4 : (best <> 0)) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : ((prefix_count (h) (pivot)) = 0)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_rank_groups h pivot best 1 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 5) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (best: Z) (pivot: Z)  (PreH1 : (pivot >= 14)) (PreH2 : (hand h )) (PreH3 : (best = (prefix_count (h) (15)))) (PreH4 : (best <> 0)) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : ((prefix_count (h) (pivot)) = 0)),
  TT && emp 
|--
  “ (best_after_rank_groups h pivot best 1 ) ”
  &&  emp
).

Definition cards_solve_entail_wit_5_1_split_goal_1 :=
forall (h: (@list Z)) (best: Z) (pivot: Z)  (PreH1 : (pivot >= 14)) (PreH2 : (hand h )) (PreH3 : (best = (prefix_count (h) (15)))) (PreH4 : (best <> 0)) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : ((prefix_count (h) (pivot)) = 0)),
  (best_after_rank_groups h pivot best 1 )
.

Definition cards_solve_entail_wit_5_2 :=
(
forall (h: (@list Z)) (c: Z) (best: Z) (pivot: Z)  (PreH1 : ((Znth pivot h 0) <> 0)) (PreH2 : (pivot < 14)) (PreH3 : (hand h )) (PreH4 : (best = (prefix_count (h) (15)))) (PreH5 : (best <> 0)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : ((prefix_count (h) (pivot)) = 0)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_rank_groups h pivot best 1 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 5) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (best: Z) (pivot: Z)  (PreH1 : ((Znth pivot h 0) <> 0)) (PreH2 : (pivot < 14)) (PreH3 : (hand h )) (PreH4 : (best = (prefix_count (h) (15)))) (PreH5 : (best <> 0)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : ((prefix_count (h) (pivot)) = 0)),
  TT && emp 
|--
  “ (best_after_rank_groups h pivot best 1 ) ”
  &&  emp
).

Definition cards_solve_entail_wit_5_2_split_goal_1 :=
forall (h: (@list Z)) (best: Z) (pivot: Z)  (PreH1 : ((Znth pivot h 0) <> 0)) (PreH2 : (pivot < 14)) (PreH3 : (hand h )) (PreH4 : (best = (prefix_count (h) (15)))) (PreH5 : (best <> 0)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : ((prefix_count (h) (pivot)) = 0)),
  (best_after_rank_groups h pivot best 1 )
.

Definition cards_solve_entail_wit_6_1 :=
(
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (pivot < 13)) (PreH6 : (count <= 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_rank_groups h pivot retval (count + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= (count + 1 )) ”
  &&  “ ((count + 1 ) <= 5) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (pivot < 13)) (PreH6 : (count <= 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  TT && emp 
|--
  “ (best_after_rank_groups h pivot retval (count + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_6_1_split_goal_1 :=
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (pivot < 13)) (PreH6 : (count <= 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  (best_after_rank_groups h pivot retval (count + 1 ) )
.

Definition cards_solve_entail_wit_6_2 :=
(
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (count = 1)) (PreH6 : (pivot >= 13)) (PreH7 : (count <= 4)) (PreH8 : (hand h )) (PreH9 : (best_after_rank_groups h pivot best count )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (1 <= count)) (PreH13 : (count <= 5)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_rank_groups h pivot retval (count + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= (count + 1 )) ”
  &&  “ ((count + 1 ) <= 5) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (count = 1)) (PreH6 : (pivot >= 13)) (PreH7 : (count <= 4)) (PreH8 : (hand h )) (PreH9 : (best_after_rank_groups h pivot best count )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (1 <= count)) (PreH13 : (count <= 5)),
  TT && emp 
|--
  “ (best_after_rank_groups h pivot retval (1 + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_6_2_split_goal_1 :=
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (count = 1)) (PreH6 : (pivot >= 13)) (PreH7 : (count <= 4)) (PreH8 : (hand h )) (PreH9 : (best_after_rank_groups h pivot best count )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (1 <= count)) (PreH13 : (count <= 5)),
  (best_after_rank_groups h pivot retval (1 + 1 ) )
.

Definition cards_solve_entail_wit_6_3 :=
(
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (pivot < 13)) (PreH6 : (count <= 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_rank_groups h pivot best (count + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= (count + 1 )) ”
  &&  “ ((count + 1 ) <= 5) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (pivot < 13)) (PreH6 : (count <= 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  TT && emp 
|--
  “ (best_after_rank_groups h pivot best (count + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_6_3_split_goal_1 :=
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (pivot < 13)) (PreH6 : (count <= 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  (best_after_rank_groups h pivot best (count + 1 ) )
.

Definition cards_solve_entail_wit_6_4 :=
(
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (count = 1)) (PreH6 : (pivot >= 13)) (PreH7 : (count <= 4)) (PreH8 : (hand h )) (PreH9 : (best_after_rank_groups h pivot best count )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (1 <= count)) (PreH13 : (count <= 5)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_rank_groups h pivot best (count + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= (count + 1 )) ”
  &&  “ ((count + 1 ) <= 5) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (count = 1)) (PreH6 : (pivot >= 13)) (PreH7 : (count <= 4)) (PreH8 : (hand h )) (PreH9 : (best_after_rank_groups h pivot best count )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (1 <= count)) (PreH13 : (count <= 5)),
  TT && emp 
|--
  “ (best_after_rank_groups h pivot best (1 + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_6_4_split_goal_1 :=
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h pivot pivot count (-1) (-1) 0 retval )) (PreH5 : (count = 1)) (PreH6 : (pivot >= 13)) (PreH7 : (count <= 4)) (PreH8 : (hand h )) (PreH9 : (best_after_rank_groups h pivot best count )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (1 <= count)) (PreH13 : (count <= 5)),
  (best_after_rank_groups h pivot best (1 + 1 ) )
.

Definition cards_solve_entail_wit_6_5 :=
(
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <> 1)) (PreH2 : (pivot >= 13)) (PreH3 : (count <= 4)) (PreH4 : (hand h )) (PreH5 : (best_after_rank_groups h pivot best count )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 5)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_rank_groups h pivot best (count + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= (count + 1 )) ”
  &&  “ ((count + 1 ) <= 5) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <> 1)) (PreH2 : (pivot >= 13)) (PreH3 : (count <= 4)) (PreH4 : (hand h )) (PreH5 : (best_after_rank_groups h pivot best count )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 5)),
  TT && emp 
|--
  “ (best_after_rank_groups h pivot best (count + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_6_5_split_goal_1 :=
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <> 1)) (PreH2 : (pivot >= 13)) (PreH3 : (count <= 4)) (PreH4 : (hand h )) (PreH5 : (best_after_rank_groups h pivot best count )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 5)),
  (best_after_rank_groups h pivot best (count + 1 ) )
.

Definition cards_solve_entail_wit_7_1 :=
(
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h 13 14 1 (-1) (-1) 0 retval )) (PreH5 : (pivot = 13)) (PreH6 : (count > 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_run_prefix h pivot retval 1 0 0 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 4) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h 13 14 1 (-1) (-1) 0 retval )) (PreH5 : (pivot = 13)) (PreH6 : (count > 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  TT && emp 
|--
  “ (best_after_run_prefix h 13 retval 1 0 0 ) ”
  &&  emp
).

Definition cards_solve_entail_wit_7_1_split_goal_1 :=
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h 13 14 1 (-1) (-1) 0 retval )) (PreH5 : (pivot = 13)) (PreH6 : (count > 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  (best_after_run_prefix h 13 retval 1 0 0 )
.

Definition cards_solve_entail_wit_7_2 :=
(
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h 13 14 1 (-1) (-1) 0 retval )) (PreH5 : (pivot = 13)) (PreH6 : (count > 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_run_prefix h pivot best 1 0 0 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 4) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h 13 14 1 (-1) (-1) 0 retval )) (PreH5 : (pivot = 13)) (PreH6 : (count > 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  TT && emp 
|--
  “ (best_after_run_prefix h 13 best 1 0 0 ) ”
  &&  emp
).

Definition cards_solve_entail_wit_7_2_split_goal_1 :=
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h 13 14 1 (-1) (-1) 0 retval )) (PreH5 : (pivot = 13)) (PreH6 : (count > 4)) (PreH7 : (hand h )) (PreH8 : (best_after_rank_groups h pivot best count )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (1 <= count)) (PreH12 : (count <= 5)),
  (best_after_run_prefix h 13 best 1 0 0 )
.

Definition cards_solve_entail_wit_7_3 :=
(
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> 13)) (PreH2 : (count > 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_run_prefix h pivot best 1 0 0 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 4) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> 13)) (PreH2 : (count > 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  TT && emp 
|--
  “ (best_after_run_prefix h pivot best 1 0 0 ) ”
  &&  emp
).

Definition cards_solve_entail_wit_7_3_split_goal_1 :=
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> 13)) (PreH2 : (count > 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  (best_after_run_prefix h pivot best 1 0 0 )
.

Definition cards_solve_entail_wit_8_1 :=
(
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count = 3)) (PreH2 : (count <> 2)) (PreH3 : (count <= 3)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count 0 0 )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 4)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_run_prefix h pivot best count 0 0 ) ”
  &&  “ (2 = (minimum_run_length (count))) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= 5) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 12) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count = 3)) (PreH2 : (count <> 2)) (PreH3 : (count <= 3)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count 0 0 )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 4)),
  TT && emp 
|--
  “ (2 = (minimum_run_length (3))) ”
  &&  emp
).

Definition cards_solve_entail_wit_8_1_split_goal_1 :=
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count = 3)) (PreH2 : (count <> 2)) (PreH3 : (count <= 3)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count 0 0 )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 4)),
  (2 = (minimum_run_length (3)))
.

Definition cards_solve_entail_wit_8_2 :=
(
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <> 3)) (PreH2 : (count = 2)) (PreH3 : (count <= 3)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count 0 0 )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 4)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_run_prefix h pivot best count 0 0 ) ”
  &&  “ (3 = (minimum_run_length (count))) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3) ”
  &&  “ (2 <= 3) ”
  &&  “ (3 <= 5) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 12) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <> 3)) (PreH2 : (count = 2)) (PreH3 : (count <= 3)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count 0 0 )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 4)),
  TT && emp 
|--
  “ (3 = (minimum_run_length (2))) ”
  &&  emp
).

Definition cards_solve_entail_wit_8_2_split_goal_1 :=
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <> 3)) (PreH2 : (count = 2)) (PreH3 : (count <= 3)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count 0 0 )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 4)),
  (3 = (minimum_run_length (2)))
.

Definition cards_solve_entail_wit_8_3 :=
(
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <> 3)) (PreH2 : (count <> 2)) (PreH3 : (count <= 3)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count 0 0 )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 4)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_run_prefix h pivot best count 0 0 ) ”
  &&  “ (5 = (minimum_run_length (count))) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3) ”
  &&  “ (2 <= 5) ”
  &&  “ (5 <= 5) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 12) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <> 3)) (PreH2 : (count <> 2)) (PreH3 : (count <= 3)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count 0 0 )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 4)),
  TT && emp 
|--
  “ (5 = (minimum_run_length (count))) ”
  &&  emp
).

Definition cards_solve_entail_wit_8_3_split_goal_1 :=
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count <> 3)) (PreH2 : (count <> 2)) (PreH3 : (count <= 3)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count 0 0 )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 4)),
  (5 = (minimum_run_length (count)))
.

Definition cards_solve_entail_wit_9 :=
(
forall (h: (@list Z)) (c: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank < 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank 0 )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank <= 12)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_run_prefix h pivot best count first_rank ((first_rank + minimum_length ) - 1 ) ) ”
  &&  “ (minimum_length = (minimum_run_length (count))) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3) ”
  &&  “ (2 <= minimum_length) ”
  &&  “ (minimum_length <= 5) ”
  &&  “ (0 <= first_rank) ”
  &&  “ (first_rank < 12) ”
  &&  “ (((first_rank + minimum_length ) - 1 ) <= ((first_rank + minimum_length ) - 1 )) ”
  &&  “ (((first_rank + minimum_length ) - 1 ) <= 15) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank < 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank 0 )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank <= 12)),
  TT && emp 
|--
  “ (best_after_run_prefix h pivot best count first_rank ((first_rank + minimum_length ) - 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_9_split_goal_1 :=
forall (h: (@list Z)) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank < 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank 0 )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank <= 12)),
  (best_after_run_prefix h pivot best count first_rank ((first_rank + minimum_length ) - 1 ) )
.

Definition cards_solve_entail_wit_10_1 :=
(
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h first_rank last_rank count (-1) (-1) 0 retval )) (PreH5 : (pivot <= last_rank)) (PreH6 : (first_rank <= pivot)) (PreH7 : (last_rank < 12)) (PreH8 : (hand h )) (PreH9 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH10 : (minimum_length = (minimum_run_length (count)))) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (1 <= count)) (PreH14 : (count <= 3)) (PreH15 : (2 <= minimum_length)) (PreH16 : (minimum_length <= 5)) (PreH17 : (0 <= first_rank)) (PreH18 : (first_rank < 12)) (PreH19 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH20 : (last_rank <= 15)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_run_prefix h pivot retval count first_rank (last_rank + 1 ) ) ”
  &&  “ (minimum_length = (minimum_run_length (count))) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3) ”
  &&  “ (2 <= minimum_length) ”
  &&  “ (minimum_length <= 5) ”
  &&  “ (0 <= first_rank) ”
  &&  “ (first_rank < 12) ”
  &&  “ (((first_rank + minimum_length ) - 1 ) <= (last_rank + 1 )) ”
  &&  “ ((last_rank + 1 ) <= 15) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h first_rank last_rank count (-1) (-1) 0 retval )) (PreH5 : (pivot <= last_rank)) (PreH6 : (first_rank <= pivot)) (PreH7 : (last_rank < 12)) (PreH8 : (hand h )) (PreH9 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH10 : (minimum_length = (minimum_run_length (count)))) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (1 <= count)) (PreH14 : (count <= 3)) (PreH15 : (2 <= minimum_length)) (PreH16 : (minimum_length <= 5)) (PreH17 : (0 <= first_rank)) (PreH18 : (first_rank < 12)) (PreH19 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH20 : (last_rank <= 15)),
  TT && emp 
|--
  “ (best_after_run_prefix h pivot retval count first_rank (last_rank + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_10_1_split_goal_1 :=
forall (h: (@list Z)) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h first_rank last_rank count (-1) (-1) 0 retval )) (PreH5 : (pivot <= last_rank)) (PreH6 : (first_rank <= pivot)) (PreH7 : (last_rank < 12)) (PreH8 : (hand h )) (PreH9 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH10 : (minimum_length = (minimum_run_length (count)))) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (1 <= count)) (PreH14 : (count <= 3)) (PreH15 : (2 <= minimum_length)) (PreH16 : (minimum_length <= 5)) (PreH17 : (0 <= first_rank)) (PreH18 : (first_rank < 12)) (PreH19 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH20 : (last_rank <= 15)),
  (best_after_run_prefix h pivot retval count first_rank (last_rank + 1 ) )
.

Definition cards_solve_entail_wit_10_2 :=
(
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h first_rank last_rank count (-1) (-1) 0 retval )) (PreH5 : (pivot <= last_rank)) (PreH6 : (first_rank <= pivot)) (PreH7 : (last_rank < 12)) (PreH8 : (hand h )) (PreH9 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH10 : (minimum_length = (minimum_run_length (count)))) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (1 <= count)) (PreH14 : (count <= 3)) (PreH15 : (2 <= minimum_length)) (PreH16 : (minimum_length <= 5)) (PreH17 : (0 <= first_rank)) (PreH18 : (first_rank < 12)) (PreH19 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH20 : (last_rank <= 15)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_run_prefix h pivot best count first_rank (last_rank + 1 ) ) ”
  &&  “ (minimum_length = (minimum_run_length (count))) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3) ”
  &&  “ (2 <= minimum_length) ”
  &&  “ (minimum_length <= 5) ”
  &&  “ (0 <= first_rank) ”
  &&  “ (first_rank < 12) ”
  &&  “ (((first_rank + minimum_length ) - 1 ) <= (last_rank + 1 )) ”
  &&  “ ((last_rank + 1 ) <= 15) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h first_rank last_rank count (-1) (-1) 0 retval )) (PreH5 : (pivot <= last_rank)) (PreH6 : (first_rank <= pivot)) (PreH7 : (last_rank < 12)) (PreH8 : (hand h )) (PreH9 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH10 : (minimum_length = (minimum_run_length (count)))) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (1 <= count)) (PreH14 : (count <= 3)) (PreH15 : (2 <= minimum_length)) (PreH16 : (minimum_length <= 5)) (PreH17 : (0 <= first_rank)) (PreH18 : (first_rank < 12)) (PreH19 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH20 : (last_rank <= 15)),
  TT && emp 
|--
  “ (best_after_run_prefix h pivot best count first_rank (last_rank + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_10_2_split_goal_1 :=
forall (h: (@list Z)) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h first_rank last_rank count (-1) (-1) 0 retval )) (PreH5 : (pivot <= last_rank)) (PreH6 : (first_rank <= pivot)) (PreH7 : (last_rank < 12)) (PreH8 : (hand h )) (PreH9 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH10 : (minimum_length = (minimum_run_length (count)))) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (1 <= count)) (PreH14 : (count <= 3)) (PreH15 : (2 <= minimum_length)) (PreH16 : (minimum_length <= 5)) (PreH17 : (0 <= first_rank)) (PreH18 : (first_rank < 12)) (PreH19 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH20 : (last_rank <= 15)),
  (best_after_run_prefix h pivot best count first_rank (last_rank + 1 ) )
.

Definition cards_solve_entail_wit_10_3 :=
(
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank > pivot)) (PreH2 : (last_rank < 12)) (PreH3 : (hand h )) (PreH4 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH5 : (minimum_length = (minimum_run_length (count)))) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 3)) (PreH10 : (2 <= minimum_length)) (PreH11 : (minimum_length <= 5)) (PreH12 : (0 <= first_rank)) (PreH13 : (first_rank < 12)) (PreH14 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH15 : (last_rank <= 15)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_run_prefix h pivot best count first_rank (last_rank + 1 ) ) ”
  &&  “ (minimum_length = (minimum_run_length (count))) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3) ”
  &&  “ (2 <= minimum_length) ”
  &&  “ (minimum_length <= 5) ”
  &&  “ (0 <= first_rank) ”
  &&  “ (first_rank < 12) ”
  &&  “ (((first_rank + minimum_length ) - 1 ) <= (last_rank + 1 )) ”
  &&  “ ((last_rank + 1 ) <= 15) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank > pivot)) (PreH2 : (last_rank < 12)) (PreH3 : (hand h )) (PreH4 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH5 : (minimum_length = (minimum_run_length (count)))) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 3)) (PreH10 : (2 <= minimum_length)) (PreH11 : (minimum_length <= 5)) (PreH12 : (0 <= first_rank)) (PreH13 : (first_rank < 12)) (PreH14 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH15 : (last_rank <= 15)),
  TT && emp 
|--
  “ (best_after_run_prefix h pivot best count first_rank (last_rank + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_10_3_split_goal_1 :=
forall (h: (@list Z)) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank > pivot)) (PreH2 : (last_rank < 12)) (PreH3 : (hand h )) (PreH4 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH5 : (minimum_length = (minimum_run_length (count)))) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 3)) (PreH10 : (2 <= minimum_length)) (PreH11 : (minimum_length <= 5)) (PreH12 : (0 <= first_rank)) (PreH13 : (first_rank < 12)) (PreH14 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH15 : (last_rank <= 15)),
  (best_after_run_prefix h pivot best count first_rank (last_rank + 1 ) )
.

Definition cards_solve_entail_wit_10_4 :=
(
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (pivot > last_rank)) (PreH2 : (first_rank <= pivot)) (PreH3 : (last_rank < 12)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH6 : (minimum_length = (minimum_run_length (count)))) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (1 <= count)) (PreH10 : (count <= 3)) (PreH11 : (2 <= minimum_length)) (PreH12 : (minimum_length <= 5)) (PreH13 : (0 <= first_rank)) (PreH14 : (first_rank < 12)) (PreH15 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH16 : (last_rank <= 15)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_run_prefix h pivot best count first_rank (last_rank + 1 ) ) ”
  &&  “ (minimum_length = (minimum_run_length (count))) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3) ”
  &&  “ (2 <= minimum_length) ”
  &&  “ (minimum_length <= 5) ”
  &&  “ (0 <= first_rank) ”
  &&  “ (first_rank < 12) ”
  &&  “ (((first_rank + minimum_length ) - 1 ) <= (last_rank + 1 )) ”
  &&  “ ((last_rank + 1 ) <= 15) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (pivot > last_rank)) (PreH2 : (first_rank <= pivot)) (PreH3 : (last_rank < 12)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH6 : (minimum_length = (minimum_run_length (count)))) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (1 <= count)) (PreH10 : (count <= 3)) (PreH11 : (2 <= minimum_length)) (PreH12 : (minimum_length <= 5)) (PreH13 : (0 <= first_rank)) (PreH14 : (first_rank < 12)) (PreH15 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH16 : (last_rank <= 15)),
  TT && emp 
|--
  “ (best_after_run_prefix h pivot best count first_rank (last_rank + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_10_4_split_goal_1 :=
forall (h: (@list Z)) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (pivot > last_rank)) (PreH2 : (first_rank <= pivot)) (PreH3 : (last_rank < 12)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH6 : (minimum_length = (minimum_run_length (count)))) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (1 <= count)) (PreH10 : (count <= 3)) (PreH11 : (2 <= minimum_length)) (PreH12 : (minimum_length <= 5)) (PreH13 : (0 <= first_rank)) (PreH14 : (first_rank < 12)) (PreH15 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH16 : (last_rank <= 15)),
  (best_after_run_prefix h pivot best count first_rank (last_rank + 1 ) )
.

Definition cards_solve_entail_wit_11 :=
(
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (last_rank >= 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank < 12)) (PreH13 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH14 : (last_rank <= 15)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_run_prefix h pivot best count (first_rank + 1 ) 0 ) ”
  &&  “ (minimum_length = (minimum_run_length (count))) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3) ”
  &&  “ (2 <= minimum_length) ”
  &&  “ (minimum_length <= 5) ”
  &&  “ (0 <= (first_rank + 1 )) ”
  &&  “ ((first_rank + 1 ) <= 12) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (last_rank >= 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank < 12)) (PreH13 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH14 : (last_rank <= 15)),
  TT && emp 
|--
  “ (best_after_run_prefix h pivot best count (first_rank + 1 ) 0 ) ”
  &&  emp
).

Definition cards_solve_entail_wit_11_split_goal_1 :=
forall (h: (@list Z)) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (last_rank >= 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank < 12)) (PreH13 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH14 : (last_rank <= 15)),
  (best_after_run_prefix h pivot best count (first_rank + 1 ) 0 )
.

Definition cards_solve_entail_wit_12 :=
(
forall (h: (@list Z)) (c: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank >= 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank 0 )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank <= 12)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_run_prefix h pivot best (count + 1 ) 0 0 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= (count + 1 )) ”
  &&  “ ((count + 1 ) <= 4) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank >= 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank 0 )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank <= 12)),
  TT && emp 
|--
  “ (best_after_run_prefix h pivot best (count + 1 ) 0 0 ) ”
  &&  emp
).

Definition cards_solve_entail_wit_12_split_goal_1 :=
forall (h: (@list Z)) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (first_rank >= 12)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count first_rank 0 )) (PreH4 : (minimum_length = (minimum_run_length (count)))) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 3)) (PreH9 : (2 <= minimum_length)) (PreH10 : (minimum_length <= 5)) (PreH11 : (0 <= first_rank)) (PreH12 : (first_rank <= 12)),
  (best_after_run_prefix h pivot best (count + 1 ) 0 0 )
.

Definition cards_solve_entail_wit_13 :=
(
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count > 3)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count 0 0 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (1 <= count)) (PreH7 : (count <= 4)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best 0 0 1 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 13) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count > 3)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count 0 0 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (1 <= count)) (PreH7 : (count <= 4)),
  TT && emp 
|--
  “ (best_after_triple_prefix h pivot best 0 0 1 ) ”
  &&  emp
).

Definition cards_solve_entail_wit_13_split_goal_1 :=
forall (h: (@list Z)) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count > 3)) (PreH2 : (hand h )) (PreH3 : (best_after_run_prefix h pivot best count 0 0 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (1 <= count)) (PreH7 : (count <= 4)),
  (best_after_triple_prefix h pivot best 0 0 1 )
.

Definition cards_solve_entail_wit_14 :=
forall (h: (@list Z)) (c: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (body_rank < 13)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank 0 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank <= 13)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best body_rank 0 1 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 15) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_entail_wit_15 :=
forall (h: (@list Z)) (c: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment < 15)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank attachment 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= attachment)) (PreH9 : (attachment <= 15)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best body_rank attachment 1 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 3) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_entail_wit_16_1 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= attachment)) (PreH18 : (attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot retval body_rank attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= attachment)) (PreH18 : (attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_triple_prefix h attachment retval body_rank attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_16_1_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= attachment)) (PreH18 : (attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  (best_after_triple_prefix h attachment retval body_rank attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_16_2 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot retval body_rank attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_triple_prefix h attachment retval body_rank attachment (1 + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_16_2_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (best_after_triple_prefix h attachment retval body_rank attachment (1 + 1 ) )
.

Definition cards_solve_entail_wit_16_3 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment < 15)) (PreH17 : (1 <= width)) (PreH18 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot retval body_rank attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment < 15)) (PreH17 : (1 <= width)) (PreH18 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_triple_prefix h body_rank retval body_rank attachment (1 + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_16_3_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment < 15)) (PreH17 : (1 <= width)) (PreH18 : (width <= 3)),
  (best_after_triple_prefix h body_rank retval body_rank attachment (1 + 1 ) )
.

Definition cards_solve_entail_wit_16_4 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot retval body_rank attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_triple_prefix h body_rank retval body_rank attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_16_4_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (best_after_triple_prefix h body_rank retval body_rank attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_16_5 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= attachment)) (PreH18 : (attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best body_rank attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= attachment)) (PreH18 : (attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_triple_prefix h attachment best body_rank attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_16_5_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= attachment)) (PreH18 : (attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  (best_after_triple_prefix h attachment best body_rank attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_16_6 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best body_rank attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_triple_prefix h attachment best body_rank attachment (1 + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_16_6_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (best_after_triple_prefix h attachment best body_rank attachment (1 + 1 ) )
.

Definition cards_solve_entail_wit_16_7 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment < 15)) (PreH17 : (1 <= width)) (PreH18 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best body_rank attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment < 15)) (PreH17 : (1 <= width)) (PreH18 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_triple_prefix h body_rank best body_rank attachment (1 + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_16_7_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= attachment)) (PreH16 : (attachment < 15)) (PreH17 : (1 <= width)) (PreH18 : (width <= 3)),
  (best_after_triple_prefix h body_rank best body_rank attachment (1 + 1 ) )
.

Definition cards_solve_entail_wit_16_8 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best body_rank attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_triple_prefix h body_rank best body_rank attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_16_8_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 3 attachment (-1) width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= attachment)) (PreH17 : (attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (best_after_triple_prefix h body_rank best body_rank attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_16_9 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment >= 13)) (PreH2 : (width <> 1)) (PreH3 : (attachment <> body_rank)) (PreH4 : (width <= 2)) (PreH5 : (hand h )) (PreH6 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (0 <= body_rank)) (PreH10 : (body_rank < 13)) (PreH11 : (0 <= attachment)) (PreH12 : (attachment < 15)) (PreH13 : (1 <= width)) (PreH14 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best body_rank attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment >= 13)) (PreH2 : (width <> 1)) (PreH3 : (attachment <> body_rank)) (PreH4 : (width <= 2)) (PreH5 : (hand h )) (PreH6 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (0 <= body_rank)) (PreH10 : (body_rank < 13)) (PreH11 : (0 <= attachment)) (PreH12 : (attachment < 15)) (PreH13 : (1 <= width)) (PreH14 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_triple_prefix h pivot best body_rank attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_16_9_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment >= 13)) (PreH2 : (width <> 1)) (PreH3 : (attachment <> body_rank)) (PreH4 : (width <= 2)) (PreH5 : (hand h )) (PreH6 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (0 <= body_rank)) (PreH10 : (body_rank < 13)) (PreH11 : (0 <= attachment)) (PreH12 : (attachment < 15)) (PreH13 : (1 <= width)) (PreH14 : (width <= 3)),
  (best_after_triple_prefix h pivot best body_rank attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_16_10 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment = body_rank)) (PreH2 : (width <= 2)) (PreH3 : (hand h )) (PreH4 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (0 <= body_rank)) (PreH8 : (body_rank < 13)) (PreH9 : (0 <= attachment)) (PreH10 : (attachment < 15)) (PreH11 : (1 <= width)) (PreH12 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best body_rank attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment = body_rank)) (PreH2 : (width <= 2)) (PreH3 : (hand h )) (PreH4 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (0 <= body_rank)) (PreH8 : (body_rank < 13)) (PreH9 : (0 <= attachment)) (PreH10 : (attachment < 15)) (PreH11 : (1 <= width)) (PreH12 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_triple_prefix h pivot best attachment attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_16_10_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment = body_rank)) (PreH2 : (width <= 2)) (PreH3 : (hand h )) (PreH4 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (0 <= body_rank)) (PreH8 : (body_rank < 13)) (PreH9 : (0 <= attachment)) (PreH10 : (attachment < 15)) (PreH11 : (1 <= width)) (PreH12 : (width <= 3)),
  (best_after_triple_prefix h pivot best attachment attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_16_11 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (attachment < 13)) (PreH4 : (width <> 1)) (PreH5 : (attachment <> body_rank)) (PreH6 : (width <= 2)) (PreH7 : (hand h )) (PreH8 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (0 <= body_rank)) (PreH12 : (body_rank < 13)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment < 15)) (PreH15 : (1 <= width)) (PreH16 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best body_rank attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (attachment < 13)) (PreH4 : (width <> 1)) (PreH5 : (attachment <> body_rank)) (PreH6 : (width <= 2)) (PreH7 : (hand h )) (PreH8 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (0 <= body_rank)) (PreH12 : (body_rank < 13)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment < 15)) (PreH15 : (1 <= width)) (PreH16 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_triple_prefix h pivot best body_rank attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_16_11_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (attachment < 13)) (PreH4 : (width <> 1)) (PreH5 : (attachment <> body_rank)) (PreH6 : (width <= 2)) (PreH7 : (hand h )) (PreH8 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (0 <= body_rank)) (PreH12 : (body_rank < 13)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment < 15)) (PreH15 : (1 <= width)) (PreH16 : (width <= 3)),
  (best_after_triple_prefix h pivot best body_rank attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_16_12 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (width = 1)) (PreH4 : (attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= attachment)) (PreH13 : (attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best body_rank attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (width = 1)) (PreH4 : (attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= attachment)) (PreH13 : (attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_triple_prefix h pivot best body_rank attachment (1 + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_16_12_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (width = 1)) (PreH4 : (attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= attachment)) (PreH13 : (attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  (best_after_triple_prefix h pivot best body_rank attachment (1 + 1 ) )
.

Definition cards_solve_entail_wit_17 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (width > 2)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= attachment)) (PreH9 : (attachment < 15)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best body_rank (attachment + 1 ) 1 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= (attachment + 1 )) ”
  &&  “ ((attachment + 1 ) <= 15) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (width > 2)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= attachment)) (PreH9 : (attachment < 15)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_triple_prefix h pivot best body_rank (attachment + 1 ) 1 ) ”
  &&  emp
).

Definition cards_solve_entail_wit_17_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (width > 2)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= attachment)) (PreH9 : (attachment < 15)) (PreH10 : (1 <= width)) (PreH11 : (width <= 3)),
  (best_after_triple_prefix h pivot best body_rank (attachment + 1 ) 1 )
.

Definition cards_solve_entail_wit_18 :=
(
forall (h: (@list Z)) (c: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment >= 15)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank attachment 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= attachment)) (PreH9 : (attachment <= 15)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank 0 0 1 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 15) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment >= 15)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank attachment 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= attachment)) (PreH9 : (attachment <= 15)),
  TT && emp 
|--
  “ (best_after_quad_prefix h pivot best body_rank 0 0 1 ) ”
  &&  emp
).

Definition cards_solve_entail_wit_18_split_goal_1 :=
forall (h: (@list Z)) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (attachment >= 15)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank attachment 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= attachment)) (PreH9 : (attachment <= 15)),
  (best_after_quad_prefix h pivot best body_rank 0 0 1 )
.

Definition cards_solve_entail_wit_19 :=
(
forall (h: (@list Z)) (c: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (first_attachment < 15)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment 0 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment <= 15)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment first_attachment 1 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= first_attachment) ”
  &&  “ (first_attachment <= 15) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (first_attachment < 15)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment 0 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment <= 15)),
  TT && emp 
|--
  “ (best_after_quad_prefix h pivot best body_rank first_attachment first_attachment 1 ) ”
  &&  emp
).

Definition cards_solve_entail_wit_19_split_goal_1 :=
forall (h: (@list Z)) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (first_attachment < 15)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment 0 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment <= 15)),
  (best_after_quad_prefix h pivot best body_rank first_attachment first_attachment 1 )
.

Definition cards_solve_entail_wit_20 :=
forall (h: (@list Z)) (c: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment < 15)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment < 15)) (PreH10 : (first_attachment <= second_attachment)) (PreH11 : (second_attachment <= 15)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment 1 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 3) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_entail_wit_21_1 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (second_attachment < 13)) (PreH9 : (width <> 1)) (PreH10 : (second_attachment <> body_rank)) (PreH11 : (first_attachment <> body_rank)) (PreH12 : (width <= 2)) (PreH13 : (hand h )) (PreH14 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH15 : (0 <= pivot)) (PreH16 : (pivot <= 14)) (PreH17 : (0 <= body_rank)) (PreH18 : (body_rank < 13)) (PreH19 : (0 <= first_attachment)) (PreH20 : (first_attachment < 15)) (PreH21 : (first_attachment <= second_attachment)) (PreH22 : (second_attachment < 15)) (PreH23 : (1 <= width)) (PreH24 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot retval body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (second_attachment < 13)) (PreH9 : (width <> 1)) (PreH10 : (second_attachment <> body_rank)) (PreH11 : (first_attachment <> body_rank)) (PreH12 : (width <= 2)) (PreH13 : (hand h )) (PreH14 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH15 : (0 <= pivot)) (PreH16 : (pivot <= 14)) (PreH17 : (0 <= body_rank)) (PreH18 : (body_rank < 13)) (PreH19 : (0 <= first_attachment)) (PreH20 : (first_attachment < 15)) (PreH21 : (first_attachment <= second_attachment)) (PreH22 : (second_attachment < 15)) (PreH23 : (1 <= width)) (PreH24 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h second_attachment retval body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_1_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (second_attachment < 13)) (PreH9 : (width <> 1)) (PreH10 : (second_attachment <> body_rank)) (PreH11 : (first_attachment <> body_rank)) (PreH12 : (width <= 2)) (PreH13 : (hand h )) (PreH14 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH15 : (0 <= pivot)) (PreH16 : (pivot <= 14)) (PreH17 : (0 <= body_rank)) (PreH18 : (body_rank < 13)) (PreH19 : (0 <= first_attachment)) (PreH20 : (first_attachment < 15)) (PreH21 : (first_attachment <= second_attachment)) (PreH22 : (second_attachment < 15)) (PreH23 : (1 <= width)) (PreH24 : (width <= 3)),
  (best_after_quad_prefix h second_attachment retval body_rank first_attachment second_attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_21_2 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (width = 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot retval body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (width = 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h second_attachment retval body_rank first_attachment second_attachment (1 + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_2_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (width = 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (best_after_quad_prefix h second_attachment retval body_rank first_attachment second_attachment (1 + 1 ) )
.

Definition cards_solve_entail_wit_21_3 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (second_attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot retval body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (second_attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h body_rank retval body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_3_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (second_attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (best_after_quad_prefix h body_rank retval body_rank first_attachment second_attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_21_4 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (second_attachment <> body_rank)) (PreH8 : (first_attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= first_attachment)) (PreH17 : (first_attachment < 15)) (PreH18 : (first_attachment <= second_attachment)) (PreH19 : (second_attachment < 15)) (PreH20 : (1 <= width)) (PreH21 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot retval body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (second_attachment <> body_rank)) (PreH8 : (first_attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= first_attachment)) (PreH17 : (first_attachment < 15)) (PreH18 : (first_attachment <= second_attachment)) (PreH19 : (second_attachment < 15)) (PreH20 : (1 <= width)) (PreH21 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h body_rank retval body_rank first_attachment second_attachment (1 + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_4_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (second_attachment <> body_rank)) (PreH8 : (first_attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= first_attachment)) (PreH17 : (first_attachment < 15)) (PreH18 : (first_attachment <= second_attachment)) (PreH19 : (second_attachment < 15)) (PreH20 : (1 <= width)) (PreH21 : (width <= 3)),
  (best_after_quad_prefix h body_rank retval body_rank first_attachment second_attachment (1 + 1 ) )
.

Definition cards_solve_entail_wit_21_5 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot retval body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h first_attachment retval body_rank first_attachment second_attachment (1 + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_5_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (best_after_quad_prefix h first_attachment retval body_rank first_attachment second_attachment (1 + 1 ) )
.

Definition cards_solve_entail_wit_21_6 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (second_attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot retval body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (second_attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h first_attachment retval body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_6_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (second_attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (best_after_quad_prefix h first_attachment retval body_rank first_attachment second_attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_21_7 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (second_attachment < 13)) (PreH9 : (width <> 1)) (PreH10 : (second_attachment <> body_rank)) (PreH11 : (first_attachment <> body_rank)) (PreH12 : (width <= 2)) (PreH13 : (hand h )) (PreH14 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH15 : (0 <= pivot)) (PreH16 : (pivot <= 14)) (PreH17 : (0 <= body_rank)) (PreH18 : (body_rank < 13)) (PreH19 : (0 <= first_attachment)) (PreH20 : (first_attachment < 15)) (PreH21 : (first_attachment <= second_attachment)) (PreH22 : (second_attachment < 15)) (PreH23 : (1 <= width)) (PreH24 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (second_attachment < 13)) (PreH9 : (width <> 1)) (PreH10 : (second_attachment <> body_rank)) (PreH11 : (first_attachment <> body_rank)) (PreH12 : (width <= 2)) (PreH13 : (hand h )) (PreH14 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH15 : (0 <= pivot)) (PreH16 : (pivot <= 14)) (PreH17 : (0 <= body_rank)) (PreH18 : (body_rank < 13)) (PreH19 : (0 <= first_attachment)) (PreH20 : (first_attachment < 15)) (PreH21 : (first_attachment <= second_attachment)) (PreH22 : (second_attachment < 15)) (PreH23 : (1 <= width)) (PreH24 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h second_attachment best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_7_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (second_attachment < 13)) (PreH9 : (width <> 1)) (PreH10 : (second_attachment <> body_rank)) (PreH11 : (first_attachment <> body_rank)) (PreH12 : (width <= 2)) (PreH13 : (hand h )) (PreH14 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH15 : (0 <= pivot)) (PreH16 : (pivot <= 14)) (PreH17 : (0 <= body_rank)) (PreH18 : (body_rank < 13)) (PreH19 : (0 <= first_attachment)) (PreH20 : (first_attachment < 15)) (PreH21 : (first_attachment <= second_attachment)) (PreH22 : (second_attachment < 15)) (PreH23 : (1 <= width)) (PreH24 : (width <= 3)),
  (best_after_quad_prefix h second_attachment best body_rank first_attachment second_attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_21_8 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (width = 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (width = 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h second_attachment best body_rank first_attachment second_attachment (1 + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_8_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = second_attachment)) (PreH6 : (pivot <> first_attachment)) (PreH7 : (pivot <> body_rank)) (PreH8 : (width = 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (best_after_quad_prefix h second_attachment best body_rank first_attachment second_attachment (1 + 1 ) )
.

Definition cards_solve_entail_wit_21_9 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (second_attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (second_attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h body_rank best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_9_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (second_attachment < 13)) (PreH7 : (width <> 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (best_after_quad_prefix h body_rank best body_rank first_attachment second_attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_21_10 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (second_attachment <> body_rank)) (PreH8 : (first_attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= first_attachment)) (PreH17 : (first_attachment < 15)) (PreH18 : (first_attachment <= second_attachment)) (PreH19 : (second_attachment < 15)) (PreH20 : (1 <= width)) (PreH21 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (second_attachment <> body_rank)) (PreH8 : (first_attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= first_attachment)) (PreH17 : (first_attachment < 15)) (PreH18 : (first_attachment <= second_attachment)) (PreH19 : (second_attachment < 15)) (PreH20 : (1 <= width)) (PreH21 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h body_rank best body_rank first_attachment second_attachment (1 + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_10_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = body_rank)) (PreH6 : (width = 1)) (PreH7 : (second_attachment <> body_rank)) (PreH8 : (first_attachment <> body_rank)) (PreH9 : (width <= 2)) (PreH10 : (hand h )) (PreH11 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH12 : (0 <= pivot)) (PreH13 : (pivot <= 14)) (PreH14 : (0 <= body_rank)) (PreH15 : (body_rank < 13)) (PreH16 : (0 <= first_attachment)) (PreH17 : (first_attachment < 15)) (PreH18 : (first_attachment <= second_attachment)) (PreH19 : (second_attachment < 15)) (PreH20 : (1 <= width)) (PreH21 : (width <= 3)),
  (best_after_quad_prefix h body_rank best body_rank first_attachment second_attachment (1 + 1 ) )
.

Definition cards_solve_entail_wit_21_11 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h first_attachment best body_rank first_attachment second_attachment (1 + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_11_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (width = 1)) (PreH8 : (second_attachment <> body_rank)) (PreH9 : (first_attachment <> body_rank)) (PreH10 : (width <= 2)) (PreH11 : (hand h )) (PreH12 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH13 : (0 <= pivot)) (PreH14 : (pivot <= 14)) (PreH15 : (0 <= body_rank)) (PreH16 : (body_rank < 13)) (PreH17 : (0 <= first_attachment)) (PreH18 : (first_attachment < 15)) (PreH19 : (first_attachment <= second_attachment)) (PreH20 : (second_attachment < 15)) (PreH21 : (1 <= width)) (PreH22 : (width <= 3)),
  (best_after_quad_prefix h first_attachment best body_rank first_attachment second_attachment (1 + 1 ) )
.

Definition cards_solve_entail_wit_21_12 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (second_attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (second_attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h first_attachment best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_12_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 24)) (PreH4 : (candidate h body_rank body_rank 4 first_attachment second_attachment width retval )) (PreH5 : (pivot = first_attachment)) (PreH6 : (pivot <> body_rank)) (PreH7 : (second_attachment < 13)) (PreH8 : (width <> 1)) (PreH9 : (second_attachment <> body_rank)) (PreH10 : (first_attachment <> body_rank)) (PreH11 : (width <= 2)) (PreH12 : (hand h )) (PreH13 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH14 : (0 <= pivot)) (PreH15 : (pivot <= 14)) (PreH16 : (0 <= body_rank)) (PreH17 : (body_rank < 13)) (PreH18 : (0 <= first_attachment)) (PreH19 : (first_attachment < 15)) (PreH20 : (first_attachment <= second_attachment)) (PreH21 : (second_attachment < 15)) (PreH22 : (1 <= width)) (PreH23 : (width <= 3)),
  (best_after_quad_prefix h first_attachment best body_rank first_attachment second_attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_21_13 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment >= 13)) (PreH2 : (width <> 1)) (PreH3 : (second_attachment <> body_rank)) (PreH4 : (first_attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= first_attachment)) (PreH13 : (first_attachment < 15)) (PreH14 : (first_attachment <= second_attachment)) (PreH15 : (second_attachment < 15)) (PreH16 : (1 <= width)) (PreH17 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment >= 13)) (PreH2 : (width <> 1)) (PreH3 : (second_attachment <> body_rank)) (PreH4 : (first_attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= first_attachment)) (PreH13 : (first_attachment < 15)) (PreH14 : (first_attachment <= second_attachment)) (PreH15 : (second_attachment < 15)) (PreH16 : (1 <= width)) (PreH17 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_13_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment >= 13)) (PreH2 : (width <> 1)) (PreH3 : (second_attachment <> body_rank)) (PreH4 : (first_attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= first_attachment)) (PreH13 : (first_attachment < 15)) (PreH14 : (first_attachment <= second_attachment)) (PreH15 : (second_attachment < 15)) (PreH16 : (1 <= width)) (PreH17 : (width <= 3)),
  (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_21_14 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (first_attachment = body_rank)) (PreH2 : (width <= 2)) (PreH3 : (hand h )) (PreH4 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (0 <= body_rank)) (PreH8 : (body_rank < 13)) (PreH9 : (0 <= first_attachment)) (PreH10 : (first_attachment < 15)) (PreH11 : (first_attachment <= second_attachment)) (PreH12 : (second_attachment < 15)) (PreH13 : (1 <= width)) (PreH14 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (first_attachment = body_rank)) (PreH2 : (width <= 2)) (PreH3 : (hand h )) (PreH4 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (0 <= body_rank)) (PreH8 : (body_rank < 13)) (PreH9 : (0 <= first_attachment)) (PreH10 : (first_attachment < 15)) (PreH11 : (first_attachment <= second_attachment)) (PreH12 : (second_attachment < 15)) (PreH13 : (1 <= width)) (PreH14 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h pivot best first_attachment first_attachment second_attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_14_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (first_attachment = body_rank)) (PreH2 : (width <= 2)) (PreH3 : (hand h )) (PreH4 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (0 <= body_rank)) (PreH8 : (body_rank < 13)) (PreH9 : (0 <= first_attachment)) (PreH10 : (first_attachment < 15)) (PreH11 : (first_attachment <= second_attachment)) (PreH12 : (second_attachment < 15)) (PreH13 : (1 <= width)) (PreH14 : (width <= 3)),
  (best_after_quad_prefix h pivot best first_attachment first_attachment second_attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_21_15 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment = body_rank)) (PreH2 : (first_attachment <> body_rank)) (PreH3 : (width <= 2)) (PreH4 : (hand h )) (PreH5 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (0 <= body_rank)) (PreH9 : (body_rank < 13)) (PreH10 : (0 <= first_attachment)) (PreH11 : (first_attachment < 15)) (PreH12 : (first_attachment <= second_attachment)) (PreH13 : (second_attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment = body_rank)) (PreH2 : (first_attachment <> body_rank)) (PreH3 : (width <= 2)) (PreH4 : (hand h )) (PreH5 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (0 <= body_rank)) (PreH9 : (body_rank < 13)) (PreH10 : (0 <= first_attachment)) (PreH11 : (first_attachment < 15)) (PreH12 : (first_attachment <= second_attachment)) (PreH13 : (second_attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h pivot best second_attachment first_attachment second_attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_15_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment = body_rank)) (PreH2 : (first_attachment <> body_rank)) (PreH3 : (width <= 2)) (PreH4 : (hand h )) (PreH5 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (0 <= body_rank)) (PreH9 : (body_rank < 13)) (PreH10 : (0 <= first_attachment)) (PreH11 : (first_attachment < 15)) (PreH12 : (first_attachment <= second_attachment)) (PreH13 : (second_attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  (best_after_quad_prefix h pivot best second_attachment first_attachment second_attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_21_16 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> second_attachment)) (PreH2 : (pivot <> first_attachment)) (PreH3 : (pivot <> body_rank)) (PreH4 : (second_attachment < 13)) (PreH5 : (width <> 1)) (PreH6 : (second_attachment <> body_rank)) (PreH7 : (first_attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= first_attachment)) (PreH16 : (first_attachment < 15)) (PreH17 : (first_attachment <= second_attachment)) (PreH18 : (second_attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> second_attachment)) (PreH2 : (pivot <> first_attachment)) (PreH3 : (pivot <> body_rank)) (PreH4 : (second_attachment < 13)) (PreH5 : (width <> 1)) (PreH6 : (second_attachment <> body_rank)) (PreH7 : (first_attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= first_attachment)) (PreH16 : (first_attachment < 15)) (PreH17 : (first_attachment <= second_attachment)) (PreH18 : (second_attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_16_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> second_attachment)) (PreH2 : (pivot <> first_attachment)) (PreH3 : (pivot <> body_rank)) (PreH4 : (second_attachment < 13)) (PreH5 : (width <> 1)) (PreH6 : (second_attachment <> body_rank)) (PreH7 : (first_attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= first_attachment)) (PreH16 : (first_attachment < 15)) (PreH17 : (first_attachment <= second_attachment)) (PreH18 : (second_attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (width + 1 ) )
.

Definition cards_solve_entail_wit_21_17 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> second_attachment)) (PreH2 : (pivot <> first_attachment)) (PreH3 : (pivot <> body_rank)) (PreH4 : (width = 1)) (PreH5 : (second_attachment <> body_rank)) (PreH6 : (first_attachment <> body_rank)) (PreH7 : (width <= 2)) (PreH8 : (hand h )) (PreH9 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (0 <= body_rank)) (PreH13 : (body_rank < 13)) (PreH14 : (0 <= first_attachment)) (PreH15 : (first_attachment < 15)) (PreH16 : (first_attachment <= second_attachment)) (PreH17 : (second_attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (width + 1 ) ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= (width + 1 )) ”
  &&  “ ((width + 1 ) <= 3) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> second_attachment)) (PreH2 : (pivot <> first_attachment)) (PreH3 : (pivot <> body_rank)) (PreH4 : (width = 1)) (PreH5 : (second_attachment <> body_rank)) (PreH6 : (first_attachment <> body_rank)) (PreH7 : (width <= 2)) (PreH8 : (hand h )) (PreH9 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (0 <= body_rank)) (PreH13 : (body_rank < 13)) (PreH14 : (0 <= first_attachment)) (PreH15 : (first_attachment < 15)) (PreH16 : (first_attachment <= second_attachment)) (PreH17 : (second_attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (1 + 1 ) ) ”
  &&  emp
).

Definition cards_solve_entail_wit_21_17_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot <> second_attachment)) (PreH2 : (pivot <> first_attachment)) (PreH3 : (pivot <> body_rank)) (PreH4 : (width = 1)) (PreH5 : (second_attachment <> body_rank)) (PreH6 : (first_attachment <> body_rank)) (PreH7 : (width <= 2)) (PreH8 : (hand h )) (PreH9 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (0 <= body_rank)) (PreH13 : (body_rank < 13)) (PreH14 : (0 <= first_attachment)) (PreH15 : (first_attachment < 15)) (PreH16 : (first_attachment <= second_attachment)) (PreH17 : (second_attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment (1 + 1 ) )
.

Definition cards_solve_entail_wit_22 :=
(
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (width > 2)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment < 15)) (PreH10 : (first_attachment <= second_attachment)) (PreH11 : (second_attachment < 15)) (PreH12 : (1 <= width)) (PreH13 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment (second_attachment + 1 ) 1 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= (second_attachment + 1 )) ”
  &&  “ ((second_attachment + 1 ) <= 15) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (width > 2)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment < 15)) (PreH10 : (first_attachment <= second_attachment)) (PreH11 : (second_attachment < 15)) (PreH12 : (1 <= width)) (PreH13 : (width <= 3)),
  TT && emp 
|--
  “ (best_after_quad_prefix h pivot best body_rank first_attachment (second_attachment + 1 ) 1 ) ”
  &&  emp
).

Definition cards_solve_entail_wit_22_split_goal_1 :=
forall (h: (@list Z)) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (width > 2)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment < 15)) (PreH10 : (first_attachment <= second_attachment)) (PreH11 : (second_attachment < 15)) (PreH12 : (1 <= width)) (PreH13 : (width <= 3)),
  (best_after_quad_prefix h pivot best body_rank first_attachment (second_attachment + 1 ) 1 )
.

Definition cards_solve_entail_wit_23 :=
(
forall (h: (@list Z)) (c: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment >= 15)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment < 15)) (PreH10 : (first_attachment <= second_attachment)) (PreH11 : (second_attachment <= 15)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank (first_attachment + 1 ) 0 1 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= (first_attachment + 1 )) ”
  &&  “ ((first_attachment + 1 ) <= 15) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment >= 15)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment < 15)) (PreH10 : (first_attachment <= second_attachment)) (PreH11 : (second_attachment <= 15)),
  TT && emp 
|--
  “ (best_after_quad_prefix h pivot best body_rank (first_attachment + 1 ) 0 1 ) ”
  &&  emp
).

Definition cards_solve_entail_wit_23_split_goal_1 :=
forall (h: (@list Z)) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (second_attachment >= 15)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment < 15)) (PreH10 : (first_attachment <= second_attachment)) (PreH11 : (second_attachment <= 15)),
  (best_after_quad_prefix h pivot best body_rank (first_attachment + 1 ) 0 1 )
.

Definition cards_solve_entail_wit_24 :=
(
forall (h: (@list Z)) (c: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (first_attachment >= 15)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment 0 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment <= 15)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best (body_rank + 1 ) 0 1 ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= (body_rank + 1 )) ”
  &&  “ ((body_rank + 1 ) <= 13) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (first_attachment >= 15)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment 0 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment <= 15)),
  TT && emp 
|--
  “ (best_after_triple_prefix h pivot best (body_rank + 1 ) 0 1 ) ”
  &&  emp
).

Definition cards_solve_entail_wit_24_split_goal_1 :=
forall (h: (@list Z)) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (first_attachment >= 15)) (PreH2 : (hand h )) (PreH3 : (best_after_quad_prefix h pivot best body_rank first_attachment 0 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank < 13)) (PreH8 : (0 <= first_attachment)) (PreH9 : (first_attachment <= 15)),
  (best_after_triple_prefix h pivot best (body_rank + 1 ) 0 1 )
.

Definition cards_solve_return_wit_1 :=
(
forall (h: (@list Z)) (c: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (body_rank >= 13)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank 0 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank <= 13)),
  (IntArray.full c 15 h )
|--
  “ (minimum h best ) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (body_rank >= 13)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank 0 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank <= 13)),
  TT && emp 
|--
  “ (minimum h best ) ”
  &&  emp
).

Definition cards_solve_return_wit_1_split_goal_1 :=
forall (h: (@list Z)) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (body_rank >= 13)) (PreH2 : (hand h )) (PreH3 : (best_after_triple_prefix h pivot best body_rank 0 1 )) (PreH4 : (0 <= pivot)) (PreH5 : (pivot <= 14)) (PreH6 : (0 <= body_rank)) (PreH7 : (body_rank <= 13)),
  (minimum h best )
.

Definition cards_solve_return_wit_2 :=
(
forall (h: (@list Z)) (c: Z) (scanned: Z) (best: Z)  (PreH1 : (best = 0)) (PreH2 : (scanned >= 15)) (PreH3 : (hand h )) (PreH4 : (0 <= scanned)) (PreH5 : (scanned <= 15)) (PreH6 : (best = (prefix_count (h) (scanned)))),
  (IntArray.full c 15 h )
|--
  “ (minimum h 0 ) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (scanned: Z) (best: Z)  (PreH1 : (best = 0)) (PreH2 : (scanned >= 15)) (PreH3 : (hand h )) (PreH4 : (0 <= scanned)) (PreH5 : (scanned <= 15)) (PreH6 : (best = (prefix_count (h) (scanned)))),
  TT && emp 
|--
  “ (minimum h 0 ) ”
  &&  emp
).

Definition cards_solve_return_wit_2_split_goal_1 :=
forall (h: (@list Z)) (scanned: Z) (best: Z)  (PreH1 : (best = 0)) (PreH2 : (scanned >= 15)) (PreH3 : (hand h )) (PreH4 : (0 <= scanned)) (PreH5 : (scanned <= 15)) (PreH6 : (best = (prefix_count (h) (scanned)))),
  (minimum h 0 )
.

Definition cards_solve_partial_solve_wit_1 :=
forall (h: (@list Z)) (c: Z) (scanned: Z) (best: Z)  (PreH1 : (scanned < 15)) (PreH2 : (hand h )) (PreH3 : (0 <= scanned)) (PreH4 : (scanned <= 15)) (PreH5 : (best = (prefix_count (h) (scanned)))),
  (IntArray.full c 15 h )
|--
  “ (scanned < 15) ”
  &&  “ (hand h ) ”
  &&  “ (0 <= scanned) ”
  &&  “ (scanned <= 15) ”
  &&  “ (best = (prefix_count (h) (scanned))) ”
  &&  (((c + (scanned * sizeof(INT)))) # Int  |-> (Znth scanned h 0))
  **  (IntArray.missing_i c scanned 0 15 h )
.

Definition cards_solve_partial_solve_wit_2 :=
forall (h: (@list Z)) (c: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot < 14)) (PreH2 : (hand h )) (PreH3 : (best = (prefix_count (h) (15)))) (PreH4 : (best <> 0)) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : ((prefix_count (h) (pivot)) = 0)),
  (IntArray.full c 15 h )
|--
  “ (pivot < 14) ”
  &&  “ (hand h ) ”
  &&  “ (best = (prefix_count (h) (15))) ”
  &&  “ (best <> 0) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ ((prefix_count (h) (pivot)) = 0) ”
  &&  (((c + (pivot * sizeof(INT)))) # Int  |-> (Znth pivot h 0))
  **  (IntArray.missing_i c pivot 0 15 h )
.

Definition cards_solve_partial_solve_wit_3 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot < 13)) (PreH2 : (count <= 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= pivot) ”
  &&  “ (pivot < 15) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 4) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 15) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 15) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ (pivot < 13) ”
  &&  “ (count <= 4) ”
  &&  “ (hand h ) ”
  &&  “ (best_after_rank_groups h pivot best count ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 5) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_partial_solve_wit_4 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (count = 1)) (PreH2 : (pivot >= 13)) (PreH3 : (count <= 4)) (PreH4 : (hand h )) (PreH5 : (best_after_rank_groups h pivot best count )) (PreH6 : (0 <= pivot)) (PreH7 : (pivot <= 14)) (PreH8 : (1 <= count)) (PreH9 : (count <= 5)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= pivot) ”
  &&  “ (pivot < 15) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 4) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 15) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 15) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ (count = 1) ”
  &&  “ (pivot >= 13) ”
  &&  “ (count <= 4) ”
  &&  “ (hand h ) ”
  &&  “ (best_after_rank_groups h pivot best count ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 5) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_partial_solve_wit_5 :=
forall (h: (@list Z)) (c: Z) (count: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = 13)) (PreH2 : (count > 4)) (PreH3 : (hand h )) (PreH4 : (best_after_rank_groups h pivot best count )) (PreH5 : (0 <= pivot)) (PreH6 : (pivot <= 14)) (PreH7 : (1 <= count)) (PreH8 : (count <= 5)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= 13) ”
  &&  “ (13 <= 14) ”
  &&  “ (14 < 15) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 4) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 15) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 15) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ (pivot = 13) ”
  &&  “ (count > 4) ”
  &&  “ (hand h ) ”
  &&  “ (best_after_rank_groups h pivot best count ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 5) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_partial_solve_wit_6 :=
forall (h: (@list Z)) (c: Z) (last_rank: Z) (first_rank: Z) (count: Z) (best: Z) (pivot: Z) (minimum_length: Z)  (PreH1 : (pivot <= last_rank)) (PreH2 : (first_rank <= pivot)) (PreH3 : (last_rank < 12)) (PreH4 : (hand h )) (PreH5 : (best_after_run_prefix h pivot best count first_rank last_rank )) (PreH6 : (minimum_length = (minimum_run_length (count)))) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (1 <= count)) (PreH10 : (count <= 3)) (PreH11 : (2 <= minimum_length)) (PreH12 : (minimum_length <= 5)) (PreH13 : (0 <= first_rank)) (PreH14 : (first_rank < 12)) (PreH15 : (((first_rank + minimum_length ) - 1 ) <= last_rank)) (PreH16 : (last_rank <= 15)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= first_rank) ”
  &&  “ (first_rank <= last_rank) ”
  &&  “ (last_rank < 15) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 4) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 15) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 15) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ (pivot <= last_rank) ”
  &&  “ (first_rank <= pivot) ”
  &&  “ (last_rank < 12) ”
  &&  “ (hand h ) ”
  &&  “ (best_after_run_prefix h pivot best count first_rank last_rank ) ”
  &&  “ (minimum_length = (minimum_run_length (count))) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 3) ”
  &&  “ (2 <= minimum_length) ”
  &&  “ (minimum_length <= 5) ”
  &&  “ (0 <= first_rank) ”
  &&  “ (first_rank < 12) ”
  &&  “ (((first_rank + minimum_length ) - 1 ) <= last_rank) ”
  &&  “ (last_rank <= 15) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_partial_solve_wit_7 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (attachment < 13)) (PreH4 : (width <> 1)) (PreH5 : (attachment <> body_rank)) (PreH6 : (width <= 2)) (PreH7 : (hand h )) (PreH8 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (0 <= body_rank)) (PreH12 : (body_rank < 13)) (PreH13 : (0 <= attachment)) (PreH14 : (attachment < 15)) (PreH15 : (1 <= width)) (PreH16 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank <= body_rank) ”
  &&  “ (body_rank < 15) ”
  &&  “ (1 <= 3) ”
  &&  “ (3 <= 4) ”
  &&  “ ((-1) <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 15) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 2) ”
  &&  “ (pivot = attachment) ”
  &&  “ (pivot <> body_rank) ”
  &&  “ (attachment < 13) ”
  &&  “ (width <> 1) ”
  &&  “ (attachment <> body_rank) ”
  &&  “ (width <= 2) ”
  &&  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best body_rank attachment width ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_partial_solve_wit_8 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (width = 1)) (PreH4 : (attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= attachment)) (PreH13 : (attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank <= body_rank) ”
  &&  “ (body_rank < 15) ”
  &&  “ (1 <= 3) ”
  &&  “ (3 <= 4) ”
  &&  “ ((-1) <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 15) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 2) ”
  &&  “ (pivot = attachment) ”
  &&  “ (pivot <> body_rank) ”
  &&  “ (width = 1) ”
  &&  “ (attachment <> body_rank) ”
  &&  “ (width <= 2) ”
  &&  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best body_rank attachment width ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_partial_solve_wit_9 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = body_rank)) (PreH2 : (width = 1)) (PreH3 : (attachment <> body_rank)) (PreH4 : (width <= 2)) (PreH5 : (hand h )) (PreH6 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH7 : (0 <= pivot)) (PreH8 : (pivot <= 14)) (PreH9 : (0 <= body_rank)) (PreH10 : (body_rank < 13)) (PreH11 : (0 <= attachment)) (PreH12 : (attachment < 15)) (PreH13 : (1 <= width)) (PreH14 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank <= body_rank) ”
  &&  “ (body_rank < 15) ”
  &&  “ (1 <= 3) ”
  &&  “ (3 <= 4) ”
  &&  “ ((-1) <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 15) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 2) ”
  &&  “ (pivot = body_rank) ”
  &&  “ (width = 1) ”
  &&  “ (attachment <> body_rank) ”
  &&  “ (width <= 2) ”
  &&  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best body_rank attachment width ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_partial_solve_wit_10 :=
forall (h: (@list Z)) (c: Z) (width: Z) (attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = body_rank)) (PreH2 : (attachment < 13)) (PreH3 : (width <> 1)) (PreH4 : (attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_triple_prefix h pivot best body_rank attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= attachment)) (PreH13 : (attachment < 15)) (PreH14 : (1 <= width)) (PreH15 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank <= body_rank) ”
  &&  “ (body_rank < 15) ”
  &&  “ (1 <= 3) ”
  &&  “ (3 <= 4) ”
  &&  “ ((-1) <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 15) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 2) ”
  &&  “ (pivot = body_rank) ”
  &&  “ (attachment < 13) ”
  &&  “ (width <> 1) ”
  &&  “ (attachment <> body_rank) ”
  &&  “ (width <= 2) ”
  &&  “ (hand h ) ”
  &&  “ (best_after_triple_prefix h pivot best body_rank attachment width ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= attachment) ”
  &&  “ (attachment < 15) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_partial_solve_wit_11 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = second_attachment)) (PreH2 : (pivot <> first_attachment)) (PreH3 : (pivot <> body_rank)) (PreH4 : (second_attachment < 13)) (PreH5 : (width <> 1)) (PreH6 : (second_attachment <> body_rank)) (PreH7 : (first_attachment <> body_rank)) (PreH8 : (width <= 2)) (PreH9 : (hand h )) (PreH10 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH11 : (0 <= pivot)) (PreH12 : (pivot <= 14)) (PreH13 : (0 <= body_rank)) (PreH14 : (body_rank < 13)) (PreH15 : (0 <= first_attachment)) (PreH16 : (first_attachment < 15)) (PreH17 : (first_attachment <= second_attachment)) (PreH18 : (second_attachment < 15)) (PreH19 : (1 <= width)) (PreH20 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank <= body_rank) ”
  &&  “ (body_rank < 15) ”
  &&  “ (1 <= 4) ”
  &&  “ (4 <= 4) ”
  &&  “ ((-1) <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ ((-1) <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 2) ”
  &&  “ (pivot = second_attachment) ”
  &&  “ (pivot <> first_attachment) ”
  &&  “ (pivot <> body_rank) ”
  &&  “ (second_attachment < 13) ”
  &&  “ (width <> 1) ”
  &&  “ (second_attachment <> body_rank) ”
  &&  “ (first_attachment <> body_rank) ”
  &&  “ (width <= 2) ”
  &&  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_partial_solve_wit_12 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = second_attachment)) (PreH2 : (pivot <> first_attachment)) (PreH3 : (pivot <> body_rank)) (PreH4 : (width = 1)) (PreH5 : (second_attachment <> body_rank)) (PreH6 : (first_attachment <> body_rank)) (PreH7 : (width <= 2)) (PreH8 : (hand h )) (PreH9 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (0 <= body_rank)) (PreH13 : (body_rank < 13)) (PreH14 : (0 <= first_attachment)) (PreH15 : (first_attachment < 15)) (PreH16 : (first_attachment <= second_attachment)) (PreH17 : (second_attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank <= body_rank) ”
  &&  “ (body_rank < 15) ”
  &&  “ (1 <= 4) ”
  &&  “ (4 <= 4) ”
  &&  “ ((-1) <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ ((-1) <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 2) ”
  &&  “ (pivot = second_attachment) ”
  &&  “ (pivot <> first_attachment) ”
  &&  “ (pivot <> body_rank) ”
  &&  “ (width = 1) ”
  &&  “ (second_attachment <> body_rank) ”
  &&  “ (first_attachment <> body_rank) ”
  &&  “ (width <= 2) ”
  &&  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_partial_solve_wit_13 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = body_rank)) (PreH2 : (second_attachment < 13)) (PreH3 : (width <> 1)) (PreH4 : (second_attachment <> body_rank)) (PreH5 : (first_attachment <> body_rank)) (PreH6 : (width <= 2)) (PreH7 : (hand h )) (PreH8 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (0 <= body_rank)) (PreH12 : (body_rank < 13)) (PreH13 : (0 <= first_attachment)) (PreH14 : (first_attachment < 15)) (PreH15 : (first_attachment <= second_attachment)) (PreH16 : (second_attachment < 15)) (PreH17 : (1 <= width)) (PreH18 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank <= body_rank) ”
  &&  “ (body_rank < 15) ”
  &&  “ (1 <= 4) ”
  &&  “ (4 <= 4) ”
  &&  “ ((-1) <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ ((-1) <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 2) ”
  &&  “ (pivot = body_rank) ”
  &&  “ (second_attachment < 13) ”
  &&  “ (width <> 1) ”
  &&  “ (second_attachment <> body_rank) ”
  &&  “ (first_attachment <> body_rank) ”
  &&  “ (width <= 2) ”
  &&  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_partial_solve_wit_14 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = body_rank)) (PreH2 : (width = 1)) (PreH3 : (second_attachment <> body_rank)) (PreH4 : (first_attachment <> body_rank)) (PreH5 : (width <= 2)) (PreH6 : (hand h )) (PreH7 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH8 : (0 <= pivot)) (PreH9 : (pivot <= 14)) (PreH10 : (0 <= body_rank)) (PreH11 : (body_rank < 13)) (PreH12 : (0 <= first_attachment)) (PreH13 : (first_attachment < 15)) (PreH14 : (first_attachment <= second_attachment)) (PreH15 : (second_attachment < 15)) (PreH16 : (1 <= width)) (PreH17 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank <= body_rank) ”
  &&  “ (body_rank < 15) ”
  &&  “ (1 <= 4) ”
  &&  “ (4 <= 4) ”
  &&  “ ((-1) <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ ((-1) <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 2) ”
  &&  “ (pivot = body_rank) ”
  &&  “ (width = 1) ”
  &&  “ (second_attachment <> body_rank) ”
  &&  “ (first_attachment <> body_rank) ”
  &&  “ (width <= 2) ”
  &&  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_partial_solve_wit_15 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = first_attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (width = 1)) (PreH4 : (second_attachment <> body_rank)) (PreH5 : (first_attachment <> body_rank)) (PreH6 : (width <= 2)) (PreH7 : (hand h )) (PreH8 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH9 : (0 <= pivot)) (PreH10 : (pivot <= 14)) (PreH11 : (0 <= body_rank)) (PreH12 : (body_rank < 13)) (PreH13 : (0 <= first_attachment)) (PreH14 : (first_attachment < 15)) (PreH15 : (first_attachment <= second_attachment)) (PreH16 : (second_attachment < 15)) (PreH17 : (1 <= width)) (PreH18 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank <= body_rank) ”
  &&  “ (body_rank < 15) ”
  &&  “ (1 <= 4) ”
  &&  “ (4 <= 4) ”
  &&  “ ((-1) <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ ((-1) <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 2) ”
  &&  “ (pivot = first_attachment) ”
  &&  “ (pivot <> body_rank) ”
  &&  “ (width = 1) ”
  &&  “ (second_attachment <> body_rank) ”
  &&  “ (first_attachment <> body_rank) ”
  &&  “ (width <= 2) ”
  &&  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_solve_partial_solve_wit_16 :=
forall (h: (@list Z)) (c: Z) (width: Z) (second_attachment: Z) (first_attachment: Z) (body_rank: Z) (best: Z) (pivot: Z)  (PreH1 : (pivot = first_attachment)) (PreH2 : (pivot <> body_rank)) (PreH3 : (second_attachment < 13)) (PreH4 : (width <> 1)) (PreH5 : (second_attachment <> body_rank)) (PreH6 : (first_attachment <> body_rank)) (PreH7 : (width <= 2)) (PreH8 : (hand h )) (PreH9 : (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width )) (PreH10 : (0 <= pivot)) (PreH11 : (pivot <= 14)) (PreH12 : (0 <= body_rank)) (PreH13 : (body_rank < 13)) (PreH14 : (0 <= first_attachment)) (PreH15 : (first_attachment < 15)) (PreH16 : (first_attachment <= second_attachment)) (PreH17 : (second_attachment < 15)) (PreH18 : (1 <= width)) (PreH19 : (width <= 3)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank <= body_rank) ”
  &&  “ (body_rank < 15) ”
  &&  “ (1 <= 4) ”
  &&  “ (4 <= 4) ”
  &&  “ ((-1) <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ ((-1) <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 2) ”
  &&  “ (pivot = first_attachment) ”
  &&  “ (pivot <> body_rank) ”
  &&  “ (second_attachment < 13) ”
  &&  “ (width <> 1) ”
  &&  “ (second_attachment <> body_rank) ”
  &&  “ (first_attachment <> body_rank) ”
  &&  “ (width <= 2) ”
  &&  “ (hand h ) ”
  &&  “ (best_after_quad_prefix h pivot best body_rank first_attachment second_attachment width ) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= 14) ”
  &&  “ (0 <= body_rank) ”
  &&  “ (body_rank < 13) ”
  &&  “ (0 <= first_attachment) ”
  &&  “ (first_attachment < 15) ”
  &&  “ (first_attachment <= second_attachment) ”
  &&  “ (second_attachment < 15) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3) ”
  &&  (IntArray.full c 15 h )
.

(*----- Function cards_needed -----*)

Definition cards_needed_safety_wit_1 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (0 <= count)) (PreH2 : (count <= 4)) (PreH3 : (0 <= width)) (PreH4 : (width <= 2)),
  ((( &( "amount" ) )) # Int  |->_)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "extra_first" ) )) # Int  |-> extra_first)
  **  ((( &( "extra_second" ) )) # Int  |-> extra_second)
  **  ((( &( "width" ) )) # Int  |-> width)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_needed_safety_wit_2 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_first)) (PreH2 : (rank <= last)) (PreH3 : (first <= rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  ((( &( "amount" ) )) # Int  |-> count)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "extra_first" ) )) # Int  |-> extra_first)
  **  ((( &( "extra_second" ) )) # Int  |-> extra_second)
  **  ((( &( "width" ) )) # Int  |-> width)
|--
  “ ((count + width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + width )) ”
.

Definition cards_needed_safety_wit_3 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_first)) (PreH2 : (first > rank)) (PreH3 : (0 <= count)) (PreH4 : (count <= 4)) (PreH5 : (0 <= width)) (PreH6 : (width <= 2)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "extra_first" ) )) # Int  |-> extra_first)
  **  ((( &( "extra_second" ) )) # Int  |-> extra_second)
  **  ((( &( "width" ) )) # Int  |-> width)
|--
  “ ((0 + width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + width )) ”
.

Definition cards_needed_safety_wit_4 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_first)) (PreH2 : (rank > last)) (PreH3 : (first <= rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "extra_first" ) )) # Int  |-> extra_first)
  **  ((( &( "extra_second" ) )) # Int  |-> extra_second)
  **  ((( &( "width" ) )) # Int  |-> width)
|--
  “ ((0 + width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + width )) ”
.

Definition cards_needed_safety_wit_5 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (rank <= last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  ((( &( "amount" ) )) # Int  |-> (count + width ))
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "extra_first" ) )) # Int  |-> extra_first)
  **  ((( &( "extra_second" ) )) # Int  |-> extra_second)
  **  ((( &( "width" ) )) # Int  |-> width)
|--
  “ (((count + width ) + width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((count + width ) + width )) ”
.

Definition cards_needed_safety_wit_6 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (first > rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  ((( &( "amount" ) )) # Int  |-> (0 + width ))
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "extra_first" ) )) # Int  |-> extra_first)
  **  ((( &( "extra_second" ) )) # Int  |-> extra_second)
  **  ((( &( "width" ) )) # Int  |-> width)
|--
  “ (((0 + width ) + width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + width ) + width )) ”
.

Definition cards_needed_safety_wit_7 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (rank > last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  ((( &( "amount" ) )) # Int  |-> (0 + width ))
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "extra_first" ) )) # Int  |-> extra_first)
  **  ((( &( "extra_second" ) )) # Int  |-> extra_second)
  **  ((( &( "width" ) )) # Int  |-> width)
|--
  “ (((0 + width ) + width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + width ) + width )) ”
.

Definition cards_needed_safety_wit_8 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (rank <= last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  ((( &( "amount" ) )) # Int  |-> count)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "extra_first" ) )) # Int  |-> extra_first)
  **  ((( &( "extra_second" ) )) # Int  |-> extra_second)
  **  ((( &( "width" ) )) # Int  |-> width)
|--
  “ ((count + width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + width )) ”
.

Definition cards_needed_safety_wit_9 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (first > rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "extra_first" ) )) # Int  |-> extra_first)
  **  ((( &( "extra_second" ) )) # Int  |-> extra_second)
  **  ((( &( "width" ) )) # Int  |-> width)
|--
  “ ((0 + width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + width )) ”
.

Definition cards_needed_safety_wit_10 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (rank > last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  ((( &( "amount" ) )) # Int  |-> 0)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "extra_first" ) )) # Int  |-> extra_first)
  **  ((( &( "extra_second" ) )) # Int  |-> extra_second)
  **  ((( &( "width" ) )) # Int  |-> width)
|--
  “ ((0 + width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + width )) ”
.

Definition cards_needed_return_wit_1 :=
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (rank <= last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ (((count + width ) + width ) = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  “ (0 <= ((count + width ) + width )) ”
  &&  “ (((count + width ) + width ) <= 8) ”
  &&  emp
) \/
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (rank <= last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ (((count + width ) + width ) = (need (rank) (first) (last) (count) (rank) (rank) (width))) ”
  &&  emp
).

Definition cards_needed_return_wit_1_split_goal_1 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (rank <= last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  (((count + width ) + width ) = (need (rank) (first) (last) (count) (rank) (rank) (width)))
.

Definition cards_needed_return_wit_2 :=
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (first > rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  TT && emp 
|--
  “ (((0 + width ) + width ) = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  “ (0 <= ((0 + width ) + width )) ”
  &&  “ (((0 + width ) + width ) <= 8) ”
  &&  emp
) \/
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (first > rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  TT && emp 
|--
  “ (((0 + width ) + width ) = (need (rank) (first) (last) (count) (rank) (rank) (width))) ”
  &&  emp
).

Definition cards_needed_return_wit_2_split_goal_1 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (first > rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  (((0 + width ) + width ) = (need (rank) (first) (last) (count) (rank) (rank) (width)))
.

Definition cards_needed_return_wit_3 :=
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (rank > last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ (((0 + width ) + width ) = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  “ (0 <= ((0 + width ) + width )) ”
  &&  “ (((0 + width ) + width ) <= 8) ”
  &&  emp
) \/
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (rank > last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ (((0 + width ) + width ) = (need (rank) (first) (last) (count) (rank) (rank) (width))) ”
  &&  emp
).

Definition cards_needed_return_wit_3_split_goal_1 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (rank > last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  (((0 + width ) + width ) = (need (rank) (first) (last) (count) (rank) (rank) (width)))
.

Definition cards_needed_return_wit_4 :=
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (rank <= last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ ((count + width ) = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  “ (0 <= (count + width )) ”
  &&  “ ((count + width ) <= 8) ”
  &&  emp
) \/
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (rank <= last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ ((count + width ) = (need (rank) (first) (last) (count) (extra_first) (rank) (width))) ”
  &&  emp
).

Definition cards_needed_return_wit_4_split_goal_1 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (rank <= last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  ((count + width ) = (need (rank) (first) (last) (count) (extra_first) (rank) (width)))
.

Definition cards_needed_return_wit_5 :=
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (first > rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  TT && emp 
|--
  “ ((0 + width ) = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  “ (0 <= (0 + width )) ”
  &&  “ ((0 + width ) <= 8) ”
  &&  emp
) \/
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (first > rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  TT && emp 
|--
  “ ((0 + width ) = (need (rank) (first) (last) (count) (extra_first) (rank) (width))) ”
  &&  emp
).

Definition cards_needed_return_wit_5_split_goal_1 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (first > rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  ((0 + width ) = (need (rank) (first) (last) (count) (extra_first) (rank) (width)))
.

Definition cards_needed_return_wit_6 :=
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (rank > last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ ((0 + width ) = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  “ (0 <= (0 + width )) ”
  &&  “ ((0 + width ) <= 8) ”
  &&  emp
) \/
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (rank > last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ ((0 + width ) = (need (rank) (first) (last) (count) (extra_first) (rank) (width))) ”
  &&  emp
).

Definition cards_needed_return_wit_6_split_goal_1 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank = extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (rank > last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  ((0 + width ) = (need (rank) (first) (last) (count) (extra_first) (rank) (width)))
.

Definition cards_needed_return_wit_7 :=
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (rank <= last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ ((count + width ) = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  “ (0 <= (count + width )) ”
  &&  “ ((count + width ) <= 8) ”
  &&  emp
) \/
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (rank <= last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ ((count + width ) = (need (rank) (first) (last) (count) (rank) (extra_second) (width))) ”
  &&  emp
).

Definition cards_needed_return_wit_7_split_goal_1 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (rank <= last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  ((count + width ) = (need (rank) (first) (last) (count) (rank) (extra_second) (width)))
.

Definition cards_needed_return_wit_8 :=
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (first > rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  TT && emp 
|--
  “ ((0 + width ) = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  “ (0 <= (0 + width )) ”
  &&  “ ((0 + width ) <= 8) ”
  &&  emp
) \/
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (first > rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  TT && emp 
|--
  “ ((0 + width ) = (need (rank) (first) (last) (count) (rank) (extra_second) (width))) ”
  &&  emp
).

Definition cards_needed_return_wit_8_split_goal_1 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (first > rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  ((0 + width ) = (need (rank) (first) (last) (count) (rank) (extra_second) (width)))
.

Definition cards_needed_return_wit_9 :=
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (rank > last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ ((0 + width ) = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  “ (0 <= (0 + width )) ”
  &&  “ ((0 + width ) <= 8) ”
  &&  emp
) \/
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (rank > last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ ((0 + width ) = (need (rank) (first) (last) (count) (rank) (extra_second) (width))) ”
  &&  emp
).

Definition cards_needed_return_wit_9_split_goal_1 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank = extra_first)) (PreH3 : (rank > last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  ((0 + width ) = (need (rank) (first) (last) (count) (rank) (extra_second) (width)))
.

Definition cards_needed_return_wit_10 :=
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (rank <= last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ (count = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= 8) ”
  &&  emp
) \/
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (rank <= last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ (count = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  emp
).

Definition cards_needed_return_wit_10_split_goal_1 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (rank <= last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  (count = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width)))
.

Definition cards_needed_return_wit_11 :=
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (first > rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  TT && emp 
|--
  “ (0 = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 8) ”
  &&  emp
) \/
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (first > rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  TT && emp 
|--
  “ (0 = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  emp
).

Definition cards_needed_return_wit_11_split_goal_1 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (first > rank)) (PreH4 : (0 <= count)) (PreH5 : (count <= 4)) (PreH6 : (0 <= width)) (PreH7 : (width <= 2)),
  (0 = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width)))
.

Definition cards_needed_return_wit_12 :=
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (rank > last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ (0 = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 8) ”
  &&  emp
) \/
(
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (rank > last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  TT && emp 
|--
  “ (0 = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width))) ”
  &&  emp
).

Definition cards_needed_return_wit_12_split_goal_1 :=
forall (rank: Z) (first: Z) (last: Z) (count: Z) (extra_first: Z) (extra_second: Z) (width: Z)  (PreH1 : (rank <> extra_second)) (PreH2 : (rank <> extra_first)) (PreH3 : (rank > last)) (PreH4 : (first <= rank)) (PreH5 : (0 <= count)) (PreH6 : (count <= 4)) (PreH7 : (0 <= width)) (PreH8 : (width <= 2)),
  (0 = (need (rank) (first) (last) (count) (extra_first) (extra_second) (width)))
.

(*----- Function cards_try -----*)

Definition cards_try_safety_wit_1 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z)  (PreH1 : (hand h )) (PreH2 : (0 <= lo)) (PreH3 : (lo <= hi)) (PreH4 : (hi < 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : ((-1) <= a)) (PreH8 : (a < 15)) (PreH9 : ((-1) <= b)) (PreH10 : (b < 15)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)),
  ((( &( "rank" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  (IntArray.full c 15 h )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_try_safety_wit_2 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z)  (PreH1 : (hand h )) (PreH2 : (0 <= rank)) (PreH3 : (rank <= 15)) (PreH4 : (1 <= q)) (PreH5 : (q <= 4)) (PreH6 : (0 <= w)) (PreH7 : (w <= 2)) (PreH8 : (checked_move_prefix h rank lo hi q a b w )),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  (IntArray.full c 15 h )
  **  ((( &( "rank" ) )) # Int  |-> rank)
|--
  “ (15 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 15) ”
.

Definition cards_try_safety_wit_3 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z) (retval: Z)  (PreH1 : ((Znth rank h 0) < retval)) (PreH2 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 8)) (PreH5 : (rank < 15)) (PreH6 : (hand h )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (checked_move_prefix h rank lo hi q a b w )),
  (IntArray.full c 15 h )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "rank" ) )) # Int  |-> rank)
|--
  “ (24 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 24) ”
.

Definition cards_try_safety_wit_4 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z) (retval: Z)  (PreH1 : ((Znth rank h 0) >= retval)) (PreH2 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 8)) (PreH5 : (rank < 15)) (PreH6 : (hand h )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (checked_move_prefix h rank lo hi q a b w )),
  (IntArray.full c 15 h )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "rank" ) )) # Int  |-> rank)
|--
  “ ((rank + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rank + 1 )) ”
.

Definition cards_try_safety_wit_5 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z) (retval: Z)  (PreH1 : ((Znth rank h 0) >= retval)) (PreH2 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 8)) (PreH5 : (rank < 15)) (PreH6 : (hand h )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (checked_move_prefix h rank lo hi q a b w )),
  (IntArray.full c 15 h )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "rank" ) )) # Int  |-> rank)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_try_safety_wit_6 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (checked_move_prefix h rank lo hi q a b w )),
  ((( &( "rank" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  (IntArray.full c 15 h )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_try_safety_wit_7 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z)  (PreH1 : (hand h )) (PreH2 : (hand current )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (feasible_candidate h lo hi q a b w )) (PreH10 : (try_subtract_state h current rank lo hi q a b w )),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  (IntArray.full c 15 current )
  **  ((( &( "rank" ) )) # Int  |-> rank)
|--
  “ (15 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 15) ”
.

Definition cards_try_safety_wit_8 :=
(
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (hand current )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (feasible_candidate h lo hi q a b w )) (PreH14 : (try_subtract_state h current rank lo hi q a b w )),
  (IntArray.full c 15 current )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "rank" ) )) # Int  |-> rank)
|--
  “ (((Znth rank current 0) - retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth rank current 0) - retval )) ”
) \/
(
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (hand current )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (feasible_candidate h lo hi q a b w )) (PreH14 : (try_subtract_state h current rank lo hi q a b w )),
  (IntArray.full c 15 current )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "rank" ) )) # Int  |-> rank)
|--
  “ (((Znth rank current 0) - retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth rank current 0) - retval )) ”
).

Definition cards_try_safety_wit_8_split_goal_1 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (hand current )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (feasible_candidate h lo hi q a b w )) (PreH14 : (try_subtract_state h current rank lo hi q a b w )),
  (IntArray.full c 15 current )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "rank" ) )) # Int  |-> rank)
|--
  “ (((Znth rank current 0) - retval ) <= INT_MAX) ”
.

Definition cards_try_safety_wit_8_split_goal_2 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (hand current )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (feasible_candidate h lo hi q a b w )) (PreH14 : (try_subtract_state h current rank lo hi q a b w )),
  (IntArray.full c 15 current )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "rank" ) )) # Int  |-> rank)
|--
  “ ((INT_MIN) <= ((Znth rank current 0) - retval )) ”
.

Definition cards_try_safety_wit_9 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (hand current )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (feasible_candidate h lo hi q a b w )) (PreH14 : (try_subtract_state h current rank lo hi q a b w )),
  (IntArray.full c 15 ((@replace_Znth Z) (rank) (((Znth rank current 0) - retval )) (current)) )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "rank" ) )) # Int  |-> rank)
|--
  “ ((rank + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rank + 1 )) ”
.

Definition cards_try_safety_wit_10 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (hand current )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (feasible_candidate h lo hi q a b w )) (PreH14 : (try_subtract_state h current rank lo hi q a b w )),
  (IntArray.full c 15 ((@replace_Znth Z) (rank) (((Znth rank current 0) - retval )) (current)) )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "rank" ) )) # Int  |-> rank)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_try_safety_wit_11 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (retval: Z)  (PreH1 : (minimum current retval )) (PreH2 : (hand h )) (PreH3 : (hand current )) (PreH4 : (current = (subtract_need (h) (lo) (hi) (q) (a) (b) (w)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (feasible_candidate h lo hi q a b w )),
  ((( &( "rank" ) )) # Int  |->_)
  **  (IntArray.full c 15 current )
  **  ((( &( "rest_best" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cards_try_safety_wit_12 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z)  (PreH1 : (hand h )) (PreH2 : (0 <= rank)) (PreH3 : (rank <= 15)) (PreH4 : (1 <= q)) (PreH5 : (q <= 4)) (PreH6 : (0 <= w)) (PreH7 : (w <= 2)) (PreH8 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH9 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH10 : (feasible_candidate h lo hi q a b w )) (PreH11 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  (IntArray.full c 15 current )
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "rest_best" ) )) # Int  |-> rest_best)
|--
  “ (15 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 15) ”
.

Definition cards_try_safety_wit_13 :=
(
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= 15)) (PreH8 : (1 <= q)) (PreH9 : (q <= 4)) (PreH10 : (0 <= w)) (PreH11 : (w <= 2)) (PreH12 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH13 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH14 : (feasible_candidate h lo hi q a b w )) (PreH15 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  (IntArray.full c 15 current )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "rest_best" ) )) # Int  |-> rest_best)
|--
  “ (((Znth rank current 0) + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth rank current 0) + retval )) ”
) \/
(
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= 15)) (PreH8 : (1 <= q)) (PreH9 : (q <= 4)) (PreH10 : (0 <= w)) (PreH11 : (w <= 2)) (PreH12 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH13 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH14 : (feasible_candidate h lo hi q a b w )) (PreH15 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  (IntArray.full c 15 current )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "rest_best" ) )) # Int  |-> rest_best)
|--
  “ (((Znth rank current 0) + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth rank current 0) + retval )) ”
).

Definition cards_try_safety_wit_13_split_goal_1 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= 15)) (PreH8 : (1 <= q)) (PreH9 : (q <= 4)) (PreH10 : (0 <= w)) (PreH11 : (w <= 2)) (PreH12 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH13 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH14 : (feasible_candidate h lo hi q a b w )) (PreH15 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  (IntArray.full c 15 current )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "rest_best" ) )) # Int  |-> rest_best)
|--
  “ (((Znth rank current 0) + retval ) <= INT_MAX) ”
.

Definition cards_try_safety_wit_13_split_goal_2 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= 15)) (PreH8 : (1 <= q)) (PreH9 : (q <= 4)) (PreH10 : (0 <= w)) (PreH11 : (w <= 2)) (PreH12 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH13 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH14 : (feasible_candidate h lo hi q a b w )) (PreH15 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  (IntArray.full c 15 current )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "rest_best" ) )) # Int  |-> rest_best)
|--
  “ ((INT_MIN) <= ((Znth rank current 0) + retval )) ”
.

Definition cards_try_safety_wit_14 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= 15)) (PreH8 : (1 <= q)) (PreH9 : (q <= 4)) (PreH10 : (0 <= w)) (PreH11 : (w <= 2)) (PreH12 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH13 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH14 : (feasible_candidate h lo hi q a b w )) (PreH15 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  (IntArray.full c 15 ((@replace_Znth Z) (rank) (((Znth rank current 0) + retval )) (current)) )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "rest_best" ) )) # Int  |-> rest_best)
|--
  “ ((rank + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rank + 1 )) ”
.

Definition cards_try_safety_wit_15 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= 15)) (PreH8 : (1 <= q)) (PreH9 : (q <= 4)) (PreH10 : (0 <= w)) (PreH11 : (w <= 2)) (PreH12 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH13 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH14 : (feasible_candidate h lo hi q a b w )) (PreH15 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  (IntArray.full c 15 ((@replace_Znth Z) (rank) (((Znth rank current 0) + retval )) (current)) )
  **  ((( &( "amount" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  ((( &( "rest_best" ) )) # Int  |-> rest_best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_try_safety_wit_16 :=
(
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH10 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH11 : (feasible_candidate h lo hi q a b w )) (PreH12 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  (IntArray.full c 15 current )
  **  ((( &( "rest_best" ) )) # Int  |-> rest_best)
|--
  “ ((rest_best + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rest_best + 1 )) ”
) \/
(
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH10 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH11 : (feasible_candidate h lo hi q a b w )) (PreH12 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  (IntArray.full c 15 current )
  **  ((( &( "rest_best" ) )) # Int  |-> rest_best)
|--
  “ ((rest_best + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rest_best + 1 )) ”
).

Definition cards_try_safety_wit_16_split_goal_1 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH10 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH11 : (feasible_candidate h lo hi q a b w )) (PreH12 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  (IntArray.full c 15 current )
  **  ((( &( "rest_best" ) )) # Int  |-> rest_best)
|--
  “ ((rest_best + 1 ) <= INT_MAX) ”
.

Definition cards_try_safety_wit_16_split_goal_2 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH10 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH11 : (feasible_candidate h lo hi q a b w )) (PreH12 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  (IntArray.full c 15 current )
  **  ((( &( "rest_best" ) )) # Int  |-> rest_best)
|--
  “ ((INT_MIN) <= (rest_best + 1 )) ”
.

Definition cards_try_safety_wit_17 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH10 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH11 : (feasible_candidate h lo hi q a b w )) (PreH12 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  ((( &( "c" ) )) # Ptr  |-> c)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  (IntArray.full c 15 current )
  **  ((( &( "rest_best" ) )) # Int  |-> rest_best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cards_try_entail_wit_1 :=
(
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z)  (PreH1 : (hand h )) (PreH2 : (0 <= lo)) (PreH3 : (lo <= hi)) (PreH4 : (hi < 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : ((-1) <= a)) (PreH8 : (a < 15)) (PreH9 : ((-1) <= b)) (PreH10 : (b < 15)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (checked_move_prefix h 0 lo hi q a b w ) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z)  (PreH1 : (hand h )) (PreH2 : (0 <= lo)) (PreH3 : (lo <= hi)) (PreH4 : (hi < 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : ((-1) <= a)) (PreH8 : (a < 15)) (PreH9 : ((-1) <= b)) (PreH10 : (b < 15)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)),
  TT && emp 
|--
  “ (checked_move_prefix h 0 lo hi q a b w ) ”
  &&  emp
).

Definition cards_try_entail_wit_1_split_goal_1 :=
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z)  (PreH1 : (hand h )) (PreH2 : (0 <= lo)) (PreH3 : (lo <= hi)) (PreH4 : (hi < 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : ((-1) <= a)) (PreH8 : (a < 15)) (PreH9 : ((-1) <= b)) (PreH10 : (b < 15)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)),
  (checked_move_prefix h 0 lo hi q a b w )
.

Definition cards_try_entail_wit_2 :=
(
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z) (retval: Z)  (PreH1 : ((Znth rank h 0) >= retval)) (PreH2 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 8)) (PreH5 : (rank < 15)) (PreH6 : (hand h )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (checked_move_prefix h rank lo hi q a b w )),
  (IntArray.full c 15 h )
|--
  “ (hand h ) ”
  &&  “ (0 <= (rank + 1 )) ”
  &&  “ ((rank + 1 ) <= 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (checked_move_prefix h (rank + 1 ) lo hi q a b w ) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z) (retval: Z)  (PreH1 : ((Znth rank h 0) >= retval)) (PreH2 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 8)) (PreH5 : (rank < 15)) (PreH6 : (hand h )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (checked_move_prefix h rank lo hi q a b w )),
  TT && emp 
|--
  “ (checked_move_prefix h (rank + 1 ) lo hi q a b w ) ”
  &&  emp
).

Definition cards_try_entail_wit_2_split_goal_1 :=
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z) (retval: Z)  (PreH1 : ((Znth rank h 0) >= retval)) (PreH2 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 8)) (PreH5 : (rank < 15)) (PreH6 : (hand h )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (checked_move_prefix h rank lo hi q a b w )),
  (checked_move_prefix h (rank + 1 ) lo hi q a b w )
.

Definition cards_try_entail_wit_3 :=
(
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (checked_move_prefix h rank lo hi q a b w )),
  (IntArray.full c 15 h )
|--
  EX (current: (@list Z)) ,
  “ (hand h ) ”
  &&  “ (hand current ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (feasible_candidate h lo hi q a b w ) ”
  &&  “ (try_subtract_state h current 0 lo hi q a b w ) ”
  &&  (IntArray.full c 15 current )
) \/
(
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (checked_move_prefix h rank lo hi q a b w )),
  TT && emp 
|--
  “ (try_subtract_state h h 0 lo hi q a b w ) ”
  &&  “ (feasible_candidate h lo hi q a b w ) ”
  &&  emp
).

Definition cards_try_entail_wit_3_split_goal_1 :=
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (checked_move_prefix h rank lo hi q a b w )),
  (try_subtract_state h h 0 lo hi q a b w )
.

Definition cards_try_entail_wit_3_split_goal_2 :=
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (checked_move_prefix h rank lo hi q a b w )),
  (feasible_candidate h lo hi q a b w )
.

Definition cards_try_entail_wit_4 :=
(
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (hand current )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (feasible_candidate h lo hi q a b w )) (PreH14 : (try_subtract_state h current rank lo hi q a b w )),
  (IntArray.full c 15 ((@replace_Znth Z) (rank) (((Znth rank current 0) - retval )) (current)) )
|--
  EX (current_2: (@list Z)) ,
  “ (hand h ) ”
  &&  “ (hand current_2 ) ”
  &&  “ (0 <= (rank + 1 )) ”
  &&  “ ((rank + 1 ) <= 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (feasible_candidate h lo hi q a b w ) ”
  &&  “ (try_subtract_state h current_2 (rank + 1 ) lo hi q a b w ) ”
  &&  (IntArray.full c 15 current_2 )
) \/
(
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (hand current )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (feasible_candidate h lo hi q a b w )) (PreH14 : (try_subtract_state h current rank lo hi q a b w )),
  TT && emp 
|--
  “ (try_subtract_state h ((@replace_Znth Z) (rank) (((Znth rank current 0) - retval )) (current)) (rank + 1 ) lo hi q a b w ) ”
  &&  “ (hand ((@replace_Znth Z) (rank) (((Znth rank current 0) - retval )) (current)) ) ”
  &&  emp
).

Definition cards_try_entail_wit_4_split_goal_1 :=
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (hand current )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (feasible_candidate h lo hi q a b w )) (PreH14 : (try_subtract_state h current rank lo hi q a b w )),
  (try_subtract_state h ((@replace_Znth Z) (rank) (((Znth rank current 0) - retval )) (current)) (rank + 1 ) lo hi q a b w )
.

Definition cards_try_entail_wit_4_split_goal_2 :=
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (hand current )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (feasible_candidate h lo hi q a b w )) (PreH14 : (try_subtract_state h current rank lo hi q a b w )),
  (hand ((@replace_Znth Z) (rank) (((Znth rank current 0) - retval )) (current)) )
.

Definition cards_try_entail_wit_5 :=
(
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (hand current )) (PreH4 : (0 <= rank)) (PreH5 : (rank <= 15)) (PreH6 : (1 <= q)) (PreH7 : (q <= 4)) (PreH8 : (0 <= w)) (PreH9 : (w <= 2)) (PreH10 : (feasible_candidate h lo hi q a b w )) (PreH11 : (try_subtract_state h current rank lo hi q a b w )),
  (IntArray.full c 15 current )
|--
  EX (current_2: (@list Z)) ,
  “ (hand h ) ”
  &&  “ (hand current_2 ) ”
  &&  “ (current_2 = (subtract_need (h) (lo) (hi) (q) (a) (b) (w))) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (feasible_candidate h lo hi q a b w ) ”
  &&  (IntArray.full c 15 current_2 )
) \/
(
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (hand current )) (PreH4 : (0 <= rank)) (PreH5 : (rank <= 15)) (PreH6 : (1 <= q)) (PreH7 : (q <= 4)) (PreH8 : (0 <= w)) (PreH9 : (w <= 2)) (PreH10 : (feasible_candidate h lo hi q a b w )) (PreH11 : (try_subtract_state h current rank lo hi q a b w )),
  TT && emp 
|--
  “ (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) ) ”
  &&  “ (current = (subtract_need (h) (lo) (hi) (q) (a) (b) (w))) ”
  &&  emp
).

Definition cards_try_entail_wit_5_split_goal_1 :=
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (hand current )) (PreH4 : (0 <= rank)) (PreH5 : (rank <= 15)) (PreH6 : (1 <= q)) (PreH7 : (q <= 4)) (PreH8 : (0 <= w)) (PreH9 : (w <= 2)) (PreH10 : (feasible_candidate h lo hi q a b w )) (PreH11 : (try_subtract_state h current rank lo hi q a b w )),
  (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )
.

Definition cards_try_entail_wit_5_split_goal_2 :=
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (hand current )) (PreH4 : (0 <= rank)) (PreH5 : (rank <= 15)) (PreH6 : (1 <= q)) (PreH7 : (q <= 4)) (PreH8 : (0 <= w)) (PreH9 : (w <= 2)) (PreH10 : (feasible_candidate h lo hi q a b w )) (PreH11 : (try_subtract_state h current rank lo hi q a b w )),
  (current = (subtract_need (h) (lo) (hi) (q) (a) (b) (w)))
.

Definition cards_try_entail_wit_6 :=
(
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (retval: Z)  (PreH1 : (minimum current retval )) (PreH2 : (hand h )) (PreH3 : (hand current )) (PreH4 : (current = (subtract_need (h) (lo) (hi) (q) (a) (b) (w)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (feasible_candidate h lo hi q a b w )),
  (IntArray.full c 15 current )
|--
  EX (current_2: (@list Z)) ,
  “ (hand h ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) ) ”
  &&  “ (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) retval ) ”
  &&  “ (feasible_candidate h lo hi q a b w ) ”
  &&  “ (try_restore_state h current_2 (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) 0 lo hi q a b w ) ”
  &&  (IntArray.full c 15 current_2 )
) \/
(
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (retval: Z)  (PreH1 : (minimum current retval )) (PreH2 : (hand h )) (PreH3 : (hand current )) (PreH4 : (current = (subtract_need (h) (lo) (hi) (q) (a) (b) (w)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (feasible_candidate h lo hi q a b w )),
  TT && emp 
|--
  “ (try_restore_state h current current 0 lo hi q a b w ) ”
  &&  emp
).

Definition cards_try_entail_wit_6_split_goal_1 :=
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (retval: Z)  (PreH1 : (minimum current retval )) (PreH2 : (hand h )) (PreH3 : (hand current )) (PreH4 : (current = (subtract_need (h) (lo) (hi) (q) (a) (b) (w)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (feasible_candidate h lo hi q a b w )),
  (try_restore_state h current current 0 lo hi q a b w )
.

Definition cards_try_entail_wit_7 :=
(
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= 15)) (PreH8 : (1 <= q)) (PreH9 : (q <= 4)) (PreH10 : (0 <= w)) (PreH11 : (w <= 2)) (PreH12 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH13 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH14 : (feasible_candidate h lo hi q a b w )) (PreH15 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  (IntArray.full c 15 ((@replace_Znth Z) (rank) (((Znth rank current 0) + retval )) (current)) )
|--
  EX (current_2: (@list Z)) ,
  “ (hand h ) ”
  &&  “ (0 <= (rank + 1 )) ”
  &&  “ ((rank + 1 ) <= 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) ) ”
  &&  “ (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best ) ”
  &&  “ (feasible_candidate h lo hi q a b w ) ”
  &&  “ (try_restore_state h current_2 (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) (rank + 1 ) lo hi q a b w ) ”
  &&  (IntArray.full c 15 current_2 )
) \/
(
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= 15)) (PreH8 : (1 <= q)) (PreH9 : (q <= 4)) (PreH10 : (0 <= w)) (PreH11 : (w <= 2)) (PreH12 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH13 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH14 : (feasible_candidate h lo hi q a b w )) (PreH15 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  TT && emp 
|--
  “ (try_restore_state h ((@replace_Znth Z) (rank) (((Znth rank current 0) + retval )) (current)) (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) (rank + 1 ) lo hi q a b w ) ”
  &&  emp
).

Definition cards_try_entail_wit_7_split_goal_1 :=
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= 15)) (PreH8 : (1 <= q)) (PreH9 : (q <= 4)) (PreH10 : (0 <= w)) (PreH11 : (w <= 2)) (PreH12 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH13 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH14 : (feasible_candidate h lo hi q a b w )) (PreH15 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  (try_restore_state h ((@replace_Znth Z) (rank) (((Znth rank current 0) + retval )) (current)) (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) (rank + 1 ) lo hi q a b w )
.

Definition cards_try_return_wit_1 :=
(
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH10 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH11 : (feasible_candidate h lo hi q a b w )) (PreH12 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  (IntArray.full c 15 current )
|--
  “ (1 <= (rest_best + 1 )) ”
  &&  “ ((rest_best + 1 ) <= 24) ”
  &&  “ (candidate h lo hi q a b w (rest_best + 1 ) ) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH10 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH11 : (feasible_candidate h lo hi q a b w )) (PreH12 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  TT && emp 
|--
  “ (candidate h lo hi q a b w (rest_best + 1 ) ) ”
  &&  “ ((rest_best + 1 ) <= 24) ”
  &&  “ (1 <= (rest_best + 1 )) ”
  &&  “ (current = h) ”
  &&  emp
).

Definition cards_try_return_wit_1_split_goal_1 :=
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH10 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH11 : (feasible_candidate h lo hi q a b w )) (PreH12 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  (candidate h lo hi q a b w (rest_best + 1 ) )
.

Definition cards_try_return_wit_1_split_goal_2 :=
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH10 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH11 : (feasible_candidate h lo hi q a b w )) (PreH12 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  ((rest_best + 1 ) <= 24)
.

Definition cards_try_return_wit_1_split_goal_3 :=
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH10 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH11 : (feasible_candidate h lo hi q a b w )) (PreH12 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  (1 <= (rest_best + 1 ))
.

Definition cards_try_return_wit_1_split_goal_4 :=
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z)  (PreH1 : (rank >= 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH10 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH11 : (feasible_candidate h lo hi q a b w )) (PreH12 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  (current = h)
.

Definition cards_try_return_wit_2 :=
(
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z) (retval: Z)  (PreH1 : ((Znth rank h 0) < retval)) (PreH2 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 8)) (PreH5 : (rank < 15)) (PreH6 : (hand h )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (checked_move_prefix h rank lo hi q a b w )),
  (IntArray.full c 15 h )
|--
  “ (1 <= 24) ”
  &&  “ (24 <= 24) ”
  &&  “ (candidate h lo hi q a b w 24 ) ”
  &&  (IntArray.full c 15 h )
) \/
(
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z) (retval: Z)  (PreH1 : ((Znth rank h 0) < retval)) (PreH2 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 8)) (PreH5 : (rank < 15)) (PreH6 : (hand h )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (checked_move_prefix h rank lo hi q a b w )),
  TT && emp 
|--
  “ (candidate h lo hi q a b w 24 ) ”
  &&  emp
).

Definition cards_try_return_wit_2_split_goal_1 :=
forall (h: (@list Z)) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z) (retval: Z)  (PreH1 : ((Znth rank h 0) < retval)) (PreH2 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 8)) (PreH5 : (rank < 15)) (PreH6 : (hand h )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (checked_move_prefix h rank lo hi q a b w )),
  (candidate h lo hi q a b w 24 )
.

Definition cards_try_partial_solve_wit_1 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z)  (PreH1 : (rank < 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (checked_move_prefix h rank lo hi q a b w )),
  (IntArray.full c 15 h )
|--
  “ (0 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (rank < 15) ”
  &&  “ (hand h ) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (checked_move_prefix h rank lo hi q a b w ) ”
  &&  (IntArray.full c 15 h )
.

Definition cards_try_partial_solve_wit_2 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (rank: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= 15)) (PreH8 : (1 <= q)) (PreH9 : (q <= 4)) (PreH10 : (0 <= w)) (PreH11 : (w <= 2)) (PreH12 : (checked_move_prefix h rank lo hi q a b w )),
  (IntArray.full c 15 h )
|--
  “ (retval = (need (rank) (lo) (hi) (q) (a) (b) (w))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 8) ”
  &&  “ (rank < 15) ”
  &&  “ (hand h ) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (checked_move_prefix h rank lo hi q a b w ) ”
  &&  (((c + (rank * sizeof(INT)))) # Int  |-> (Znth rank h 0))
  **  (IntArray.missing_i c rank 0 15 h )
.

Definition cards_try_partial_solve_wit_3 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z)  (PreH1 : (rank < 15)) (PreH2 : (hand h )) (PreH3 : (hand current )) (PreH4 : (0 <= rank)) (PreH5 : (rank <= 15)) (PreH6 : (1 <= q)) (PreH7 : (q <= 4)) (PreH8 : (0 <= w)) (PreH9 : (w <= 2)) (PreH10 : (feasible_candidate h lo hi q a b w )) (PreH11 : (try_subtract_state h current rank lo hi q a b w )),
  (IntArray.full c 15 current )
|--
  “ (0 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (rank < 15) ”
  &&  “ (hand h ) ”
  &&  “ (hand current ) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (feasible_candidate h lo hi q a b w ) ”
  &&  “ (try_subtract_state h current rank lo hi q a b w ) ”
  &&  (IntArray.full c 15 current )
.

Definition cards_try_partial_solve_wit_4 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (hand current )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (feasible_candidate h lo hi q a b w )) (PreH14 : (try_subtract_state h current rank lo hi q a b w )),
  (IntArray.full c 15 current )
|--
  “ (retval = (need (rank) (lo) (hi) (q) (a) (b) (w))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 8) ”
  &&  “ (rank < 15) ”
  &&  “ (hand h ) ”
  &&  “ (hand current ) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (feasible_candidate h lo hi q a b w ) ”
  &&  “ (try_subtract_state h current rank lo hi q a b w ) ”
  &&  (((c + (rank * sizeof(INT)))) # Int  |-> (Znth rank current 0))
  **  (IntArray.missing_i c rank 0 15 current )
.

Definition cards_try_partial_solve_wit_5 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (hand current )) (PreH7 : (0 <= rank)) (PreH8 : (rank <= 15)) (PreH9 : (1 <= q)) (PreH10 : (q <= 4)) (PreH11 : (0 <= w)) (PreH12 : (w <= 2)) (PreH13 : (feasible_candidate h lo hi q a b w )) (PreH14 : (try_subtract_state h current rank lo hi q a b w )),
  (IntArray.full c 15 current )
|--
  “ (retval = (need (rank) (lo) (hi) (q) (a) (b) (w))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 8) ”
  &&  “ (rank < 15) ”
  &&  “ (hand h ) ”
  &&  “ (hand current ) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (feasible_candidate h lo hi q a b w ) ”
  &&  “ (try_subtract_state h current rank lo hi q a b w ) ”
  &&  (((c + (rank * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i c rank 0 15 current )
.

Definition cards_try_partial_solve_wit_6 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z))  (PreH1 : (hand h )) (PreH2 : (hand current )) (PreH3 : (current = (subtract_need (h) (lo) (hi) (q) (a) (b) (w)))) (PreH4 : (1 <= q)) (PreH5 : (q <= 4)) (PreH6 : (0 <= w)) (PreH7 : (w <= 2)) (PreH8 : (feasible_candidate h lo hi q a b w )),
  (IntArray.full c 15 current )
|--
  “ (hand current ) ”
  &&  “ (hand h ) ”
  &&  “ (hand current ) ”
  &&  “ (current = (subtract_need (h) (lo) (hi) (q) (a) (b) (w))) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (feasible_candidate h lo hi q a b w ) ”
  &&  (IntArray.full c 15 current )
.

Definition cards_try_partial_solve_wit_7 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z)  (PreH1 : (rank < 15)) (PreH2 : (hand h )) (PreH3 : (0 <= rank)) (PreH4 : (rank <= 15)) (PreH5 : (1 <= q)) (PreH6 : (q <= 4)) (PreH7 : (0 <= w)) (PreH8 : (w <= 2)) (PreH9 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH10 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH11 : (feasible_candidate h lo hi q a b w )) (PreH12 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  (IntArray.full c 15 current )
|--
  “ (0 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (rank < 15) ”
  &&  “ (hand h ) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) ) ”
  &&  “ (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best ) ”
  &&  “ (feasible_candidate h lo hi q a b w ) ”
  &&  “ (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w ) ”
  &&  (IntArray.full c 15 current )
.

Definition cards_try_partial_solve_wit_8 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= 15)) (PreH8 : (1 <= q)) (PreH9 : (q <= 4)) (PreH10 : (0 <= w)) (PreH11 : (w <= 2)) (PreH12 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH13 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH14 : (feasible_candidate h lo hi q a b w )) (PreH15 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  (IntArray.full c 15 current )
|--
  “ (retval = (need (rank) (lo) (hi) (q) (a) (b) (w))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 8) ”
  &&  “ (rank < 15) ”
  &&  “ (hand h ) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) ) ”
  &&  “ (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best ) ”
  &&  “ (feasible_candidate h lo hi q a b w ) ”
  &&  “ (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w ) ”
  &&  (((c + (rank * sizeof(INT)))) # Int  |-> (Znth rank current 0))
  **  (IntArray.missing_i c rank 0 15 current )
.

Definition cards_try_partial_solve_wit_9 :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) (current: (@list Z)) (rank: Z) (rest_best: Z) (retval: Z)  (PreH1 : (retval = (need (rank) (lo) (hi) (q) (a) (b) (w)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 8)) (PreH4 : (rank < 15)) (PreH5 : (hand h )) (PreH6 : (0 <= rank)) (PreH7 : (rank <= 15)) (PreH8 : (1 <= q)) (PreH9 : (q <= 4)) (PreH10 : (0 <= w)) (PreH11 : (w <= 2)) (PreH12 : (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) )) (PreH13 : (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best )) (PreH14 : (feasible_candidate h lo hi q a b w )) (PreH15 : (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w )),
  (IntArray.full c 15 current )
|--
  “ (retval = (need (rank) (lo) (hi) (q) (a) (b) (w))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 8) ”
  &&  “ (rank < 15) ”
  &&  “ (hand h ) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  “ (hand (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) ) ”
  &&  “ (minimum (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rest_best ) ”
  &&  “ (feasible_candidate h lo hi q a b w ) ”
  &&  “ (try_restore_state h current (subtract_need (h) (lo) (hi) (q) (a) (b) (w)) rank lo hi q a b w ) ”
  &&  (((c + (rank * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i c rank 0 15 current )
.

Definition cards_try_try_body_entail_try_call :=
forall (h: (@list Z)) (c: Z) (lo: Z) (hi: Z) (q: Z) (a: Z) (b: Z) (w: Z) ,
  (“ (hand h ) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ ((-1) <= a) ”
  &&  “ (a < 15) ”
  &&  “ ((-1) <= b) ”
  &&  “ (b < 15) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  (IntArray.full c 15 h ))
|--
EX (h_2: (@list Z)) ,
  (“ (hand h_2 ) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < 15) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 4) ”
  &&  “ ((-1) <= a) ”
  &&  “ (a < 15) ”
  &&  “ ((-1) <= b) ”
  &&  “ (b < 15) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= 2) ”
  &&  (IntArray.full c 15 h_2 ))
  **
  (ALL (retval: Z),
  (“ (1 <= retval) ”
  &&  “ (retval <= 24) ”
  &&  “ (candidate h_2 lo hi q a b w retval ) ”
  &&  (IntArray.full c 15 h_2 ))
  -*
  (“ (1 <= retval) ”
  &&  “ (retval <= 24) ”
  &&  “ (candidate h lo hi q a b w retval ) ”
  &&  (IntArray.full c 15 h )))
.

Definition cards_solve_solve_body_entail_solve_call :=
forall (h: (@list Z)) (c: Z) ,
  (“ (hand h ) ”
  &&  (IntArray.full c 15 h ))
|--
EX (h_2: (@list Z)) ,
  (“ (hand h_2 ) ”
  &&  (IntArray.full c 15 h_2 ))
  **
  (ALL (retval: Z),
  (“ (minimum h_2 retval ) ”
  &&  (IntArray.full c 15 h_2 ))
  -*
  (“ (minimum h retval ) ”
  &&  (IntArray.full c 15 h )))
.

Module Type VC_Correct.


Axiom proof_of_cards_solve_safety_wit_1 : cards_solve_safety_wit_1.
Axiom proof_of_cards_solve_safety_wit_2 : cards_solve_safety_wit_2.
Axiom proof_of_cards_solve_safety_wit_3 : cards_solve_safety_wit_3.
Axiom proof_of_cards_solve_safety_wit_4 : cards_solve_safety_wit_4.
Axiom proof_of_cards_solve_safety_wit_5 : cards_solve_safety_wit_5.
Axiom proof_of_cards_solve_safety_wit_6 : cards_solve_safety_wit_6.
Axiom proof_of_cards_solve_safety_wit_7 : cards_solve_safety_wit_7.
Axiom proof_of_cards_solve_safety_wit_8 : cards_solve_safety_wit_8.
Axiom proof_of_cards_solve_safety_wit_9 : cards_solve_safety_wit_9.
Axiom proof_of_cards_solve_safety_wit_10 : cards_solve_safety_wit_10.
Axiom proof_of_cards_solve_safety_wit_11 : cards_solve_safety_wit_11.
Axiom proof_of_cards_solve_safety_wit_12 : cards_solve_safety_wit_12.
Axiom proof_of_cards_solve_safety_wit_13 : cards_solve_safety_wit_13.
Axiom proof_of_cards_solve_safety_wit_14 : cards_solve_safety_wit_14.
Axiom proof_of_cards_solve_safety_wit_15 : cards_solve_safety_wit_15.
Axiom proof_of_cards_solve_safety_wit_16 : cards_solve_safety_wit_16.
Axiom proof_of_cards_solve_safety_wit_17 : cards_solve_safety_wit_17.
Axiom proof_of_cards_solve_safety_wit_18 : cards_solve_safety_wit_18.
Axiom proof_of_cards_solve_safety_wit_19 : cards_solve_safety_wit_19.
Axiom proof_of_cards_solve_safety_wit_20 : cards_solve_safety_wit_20.
Axiom proof_of_cards_solve_safety_wit_21 : cards_solve_safety_wit_21.
Axiom proof_of_cards_solve_safety_wit_22 : cards_solve_safety_wit_22.
Axiom proof_of_cards_solve_safety_wit_23 : cards_solve_safety_wit_23.
Axiom proof_of_cards_solve_safety_wit_24 : cards_solve_safety_wit_24.
Axiom proof_of_cards_solve_safety_wit_25 : cards_solve_safety_wit_25.
Axiom proof_of_cards_solve_safety_wit_26 : cards_solve_safety_wit_26.
Axiom proof_of_cards_solve_safety_wit_27 : cards_solve_safety_wit_27.
Axiom proof_of_cards_solve_safety_wit_28 : cards_solve_safety_wit_28.
Axiom proof_of_cards_solve_safety_wit_29 : cards_solve_safety_wit_29.
Axiom proof_of_cards_solve_safety_wit_30 : cards_solve_safety_wit_30.
Axiom proof_of_cards_solve_safety_wit_31 : cards_solve_safety_wit_31.
Axiom proof_of_cards_solve_safety_wit_32 : cards_solve_safety_wit_32.
Axiom proof_of_cards_solve_safety_wit_33 : cards_solve_safety_wit_33.
Axiom proof_of_cards_solve_safety_wit_34 : cards_solve_safety_wit_34.
Axiom proof_of_cards_solve_safety_wit_35 : cards_solve_safety_wit_35.
Axiom proof_of_cards_solve_safety_wit_36 : cards_solve_safety_wit_36.
Axiom proof_of_cards_solve_safety_wit_37 : cards_solve_safety_wit_37.
Axiom proof_of_cards_solve_safety_wit_38 : cards_solve_safety_wit_38.
Axiom proof_of_cards_solve_safety_wit_39 : cards_solve_safety_wit_39.
Axiom proof_of_cards_solve_safety_wit_40 : cards_solve_safety_wit_40.
Axiom proof_of_cards_solve_safety_wit_41 : cards_solve_safety_wit_41.
Axiom proof_of_cards_solve_safety_wit_42 : cards_solve_safety_wit_42.
Axiom proof_of_cards_solve_safety_wit_43 : cards_solve_safety_wit_43.
Axiom proof_of_cards_solve_safety_wit_44 : cards_solve_safety_wit_44.
Axiom proof_of_cards_solve_safety_wit_45 : cards_solve_safety_wit_45.
Axiom proof_of_cards_solve_safety_wit_46 : cards_solve_safety_wit_46.
Axiom proof_of_cards_solve_safety_wit_47 : cards_solve_safety_wit_47.
Axiom proof_of_cards_solve_safety_wit_48 : cards_solve_safety_wit_48.
Axiom proof_of_cards_solve_safety_wit_49 : cards_solve_safety_wit_49.
Axiom proof_of_cards_solve_safety_wit_50 : cards_solve_safety_wit_50.
Axiom proof_of_cards_solve_safety_wit_51 : cards_solve_safety_wit_51.
Axiom proof_of_cards_solve_safety_wit_52 : cards_solve_safety_wit_52.
Axiom proof_of_cards_solve_safety_wit_53 : cards_solve_safety_wit_53.
Axiom proof_of_cards_solve_safety_wit_54 : cards_solve_safety_wit_54.
Axiom proof_of_cards_solve_safety_wit_55 : cards_solve_safety_wit_55.
Axiom proof_of_cards_solve_safety_wit_56 : cards_solve_safety_wit_56.
Axiom proof_of_cards_solve_safety_wit_57 : cards_solve_safety_wit_57.
Axiom proof_of_cards_solve_safety_wit_58 : cards_solve_safety_wit_58.
Axiom proof_of_cards_solve_safety_wit_59 : cards_solve_safety_wit_59.
Axiom proof_of_cards_solve_safety_wit_60 : cards_solve_safety_wit_60.
Axiom proof_of_cards_solve_safety_wit_61 : cards_solve_safety_wit_61.
Axiom proof_of_cards_solve_safety_wit_62 : cards_solve_safety_wit_62.
Axiom proof_of_cards_solve_safety_wit_63 : cards_solve_safety_wit_63.
Axiom proof_of_cards_solve_safety_wit_64 : cards_solve_safety_wit_64.
Axiom proof_of_cards_solve_safety_wit_65 : cards_solve_safety_wit_65.
Axiom proof_of_cards_solve_safety_wit_66 : cards_solve_safety_wit_66.
Axiom proof_of_cards_solve_safety_wit_67 : cards_solve_safety_wit_67.
Axiom proof_of_cards_solve_safety_wit_68 : cards_solve_safety_wit_68.
Axiom proof_of_cards_solve_safety_wit_69 : cards_solve_safety_wit_69.
Axiom proof_of_cards_solve_safety_wit_70 : cards_solve_safety_wit_70.
Axiom proof_of_cards_solve_safety_wit_71 : cards_solve_safety_wit_71.
Axiom proof_of_cards_solve_safety_wit_72 : cards_solve_safety_wit_72.
Axiom proof_of_cards_solve_safety_wit_73 : cards_solve_safety_wit_73.
Axiom proof_of_cards_solve_safety_wit_74 : cards_solve_safety_wit_74.
Axiom proof_of_cards_solve_safety_wit_75 : cards_solve_safety_wit_75.
Axiom proof_of_cards_solve_safety_wit_76 : cards_solve_safety_wit_76.
Axiom proof_of_cards_solve_safety_wit_77 : cards_solve_safety_wit_77.
Axiom proof_of_cards_solve_safety_wit_78 : cards_solve_safety_wit_78.
Axiom proof_of_cards_solve_safety_wit_79 : cards_solve_safety_wit_79.
Axiom proof_of_cards_solve_safety_wit_80 : cards_solve_safety_wit_80.
Axiom proof_of_cards_solve_safety_wit_81 : cards_solve_safety_wit_81.
Axiom proof_of_cards_solve_safety_wit_82 : cards_solve_safety_wit_82.
Axiom proof_of_cards_solve_safety_wit_83 : cards_solve_safety_wit_83.
Axiom proof_of_cards_solve_safety_wit_84 : cards_solve_safety_wit_84.
Axiom proof_of_cards_solve_safety_wit_85 : cards_solve_safety_wit_85.
Axiom proof_of_cards_solve_safety_wit_86 : cards_solve_safety_wit_86.
Axiom proof_of_cards_solve_safety_wit_87 : cards_solve_safety_wit_87.
Axiom proof_of_cards_solve_safety_wit_88 : cards_solve_safety_wit_88.
Axiom proof_of_cards_solve_safety_wit_89 : cards_solve_safety_wit_89.
Axiom proof_of_cards_solve_safety_wit_90 : cards_solve_safety_wit_90.
Axiom proof_of_cards_solve_safety_wit_91 : cards_solve_safety_wit_91.
Axiom proof_of_cards_solve_safety_wit_92 : cards_solve_safety_wit_92.
Axiom proof_of_cards_solve_safety_wit_93 : cards_solve_safety_wit_93.
Axiom proof_of_cards_solve_safety_wit_94 : cards_solve_safety_wit_94.
Axiom proof_of_cards_solve_safety_wit_95 : cards_solve_safety_wit_95.
Axiom proof_of_cards_solve_safety_wit_96 : cards_solve_safety_wit_96.
Axiom proof_of_cards_solve_safety_wit_97 : cards_solve_safety_wit_97.
Axiom proof_of_cards_solve_safety_wit_98 : cards_solve_safety_wit_98.
Axiom proof_of_cards_solve_safety_wit_99 : cards_solve_safety_wit_99.
Axiom proof_of_cards_solve_safety_wit_100 : cards_solve_safety_wit_100.
Axiom proof_of_cards_solve_safety_wit_101 : cards_solve_safety_wit_101.
Axiom proof_of_cards_solve_safety_wit_102 : cards_solve_safety_wit_102.
Axiom proof_of_cards_solve_safety_wit_103 : cards_solve_safety_wit_103.
Axiom proof_of_cards_solve_safety_wit_104 : cards_solve_safety_wit_104.
Axiom proof_of_cards_solve_safety_wit_105 : cards_solve_safety_wit_105.
Axiom proof_of_cards_solve_safety_wit_106 : cards_solve_safety_wit_106.
Axiom proof_of_cards_solve_safety_wit_107 : cards_solve_safety_wit_107.
Axiom proof_of_cards_solve_safety_wit_108 : cards_solve_safety_wit_108.
Axiom proof_of_cards_solve_safety_wit_109 : cards_solve_safety_wit_109.
Axiom proof_of_cards_solve_safety_wit_110 : cards_solve_safety_wit_110.
Axiom proof_of_cards_solve_safety_wit_111 : cards_solve_safety_wit_111.
Axiom proof_of_cards_solve_safety_wit_112 : cards_solve_safety_wit_112.
Axiom proof_of_cards_solve_safety_wit_113 : cards_solve_safety_wit_113.
Axiom proof_of_cards_solve_safety_wit_114 : cards_solve_safety_wit_114.
Axiom proof_of_cards_solve_safety_wit_115 : cards_solve_safety_wit_115.
Axiom proof_of_cards_solve_safety_wit_116 : cards_solve_safety_wit_116.
Axiom proof_of_cards_solve_safety_wit_117 : cards_solve_safety_wit_117.
Axiom proof_of_cards_solve_safety_wit_118 : cards_solve_safety_wit_118.
Axiom proof_of_cards_solve_safety_wit_119 : cards_solve_safety_wit_119.
Axiom proof_of_cards_solve_safety_wit_120 : cards_solve_safety_wit_120.
Axiom proof_of_cards_solve_safety_wit_121 : cards_solve_safety_wit_121.
Axiom proof_of_cards_solve_safety_wit_122 : cards_solve_safety_wit_122.
Axiom proof_of_cards_solve_safety_wit_123 : cards_solve_safety_wit_123.
Axiom proof_of_cards_solve_safety_wit_124 : cards_solve_safety_wit_124.
Axiom proof_of_cards_solve_safety_wit_125 : cards_solve_safety_wit_125.
Axiom proof_of_cards_solve_safety_wit_126 : cards_solve_safety_wit_126.
Axiom proof_of_cards_solve_safety_wit_127 : cards_solve_safety_wit_127.
Axiom proof_of_cards_solve_safety_wit_128 : cards_solve_safety_wit_128.
Axiom proof_of_cards_solve_safety_wit_129 : cards_solve_safety_wit_129.
Axiom proof_of_cards_solve_safety_wit_130 : cards_solve_safety_wit_130.
Axiom proof_of_cards_solve_safety_wit_131 : cards_solve_safety_wit_131.
Axiom proof_of_cards_solve_safety_wit_132 : cards_solve_safety_wit_132.
Axiom proof_of_cards_solve_safety_wit_133 : cards_solve_safety_wit_133.
Axiom proof_of_cards_solve_safety_wit_134 : cards_solve_safety_wit_134.
Axiom proof_of_cards_solve_safety_wit_135 : cards_solve_safety_wit_135.
Axiom proof_of_cards_solve_safety_wit_136 : cards_solve_safety_wit_136.
Axiom proof_of_cards_solve_safety_wit_137 : cards_solve_safety_wit_137.
Axiom proof_of_cards_solve_safety_wit_138 : cards_solve_safety_wit_138.
Axiom proof_of_cards_solve_safety_wit_139 : cards_solve_safety_wit_139.
Axiom proof_of_cards_solve_safety_wit_140 : cards_solve_safety_wit_140.
Axiom proof_of_cards_solve_safety_wit_141 : cards_solve_safety_wit_141.
Axiom proof_of_cards_solve_safety_wit_142 : cards_solve_safety_wit_142.
Axiom proof_of_cards_solve_safety_wit_143 : cards_solve_safety_wit_143.
Axiom proof_of_cards_solve_safety_wit_144 : cards_solve_safety_wit_144.
Axiom proof_of_cards_solve_safety_wit_145 : cards_solve_safety_wit_145.
Axiom proof_of_cards_solve_safety_wit_146 : cards_solve_safety_wit_146.
Axiom proof_of_cards_solve_safety_wit_147 : cards_solve_safety_wit_147.
Axiom proof_of_cards_solve_safety_wit_148 : cards_solve_safety_wit_148.
Axiom proof_of_cards_solve_safety_wit_149 : cards_solve_safety_wit_149.
Axiom proof_of_cards_solve_safety_wit_150 : cards_solve_safety_wit_150.
Axiom proof_of_cards_solve_safety_wit_151 : cards_solve_safety_wit_151.
Axiom proof_of_cards_solve_safety_wit_152 : cards_solve_safety_wit_152.
Axiom proof_of_cards_solve_safety_wit_153 : cards_solve_safety_wit_153.
Axiom proof_of_cards_solve_safety_wit_154 : cards_solve_safety_wit_154.
Axiom proof_of_cards_solve_safety_wit_155 : cards_solve_safety_wit_155.
Axiom proof_of_cards_solve_safety_wit_156 : cards_solve_safety_wit_156.
Axiom proof_of_cards_solve_safety_wit_157 : cards_solve_safety_wit_157.
Axiom proof_of_cards_solve_safety_wit_158 : cards_solve_safety_wit_158.
Axiom proof_of_cards_solve_safety_wit_159 : cards_solve_safety_wit_159.
Axiom proof_of_cards_solve_safety_wit_160 : cards_solve_safety_wit_160.
Axiom proof_of_cards_solve_safety_wit_161 : cards_solve_safety_wit_161.
Axiom proof_of_cards_solve_safety_wit_162 : cards_solve_safety_wit_162.
Axiom proof_of_cards_solve_safety_wit_163 : cards_solve_safety_wit_163.
Axiom proof_of_cards_solve_safety_wit_164 : cards_solve_safety_wit_164.
Axiom proof_of_cards_solve_safety_wit_165 : cards_solve_safety_wit_165.
Axiom proof_of_cards_solve_safety_wit_166 : cards_solve_safety_wit_166.
Axiom proof_of_cards_solve_safety_wit_167 : cards_solve_safety_wit_167.
Axiom proof_of_cards_solve_safety_wit_168 : cards_solve_safety_wit_168.
Axiom proof_of_cards_solve_safety_wit_169 : cards_solve_safety_wit_169.
Axiom proof_of_cards_solve_safety_wit_170 : cards_solve_safety_wit_170.
Axiom proof_of_cards_solve_safety_wit_171 : cards_solve_safety_wit_171.
Axiom proof_of_cards_solve_safety_wit_172 : cards_solve_safety_wit_172.
Axiom proof_of_cards_solve_safety_wit_173 : cards_solve_safety_wit_173.
Axiom proof_of_cards_solve_safety_wit_174 : cards_solve_safety_wit_174.
Axiom proof_of_cards_solve_safety_wit_175 : cards_solve_safety_wit_175.
Axiom proof_of_cards_solve_safety_wit_176 : cards_solve_safety_wit_176.
Axiom proof_of_cards_solve_safety_wit_177 : cards_solve_safety_wit_177.
Axiom proof_of_cards_solve_safety_wit_178 : cards_solve_safety_wit_178.
Axiom proof_of_cards_solve_safety_wit_179 : cards_solve_safety_wit_179.
Axiom proof_of_cards_solve_safety_wit_180 : cards_solve_safety_wit_180.
Axiom proof_of_cards_solve_safety_wit_181 : cards_solve_safety_wit_181.
Axiom proof_of_cards_solve_safety_wit_182 : cards_solve_safety_wit_182.
Axiom proof_of_cards_solve_entail_wit_1 : cards_solve_entail_wit_1.
Axiom proof_of_cards_solve_entail_wit_2 : cards_solve_entail_wit_2.
Axiom proof_of_cards_solve_entail_wit_3 : cards_solve_entail_wit_3.
Axiom proof_of_cards_solve_entail_wit_4 : cards_solve_entail_wit_4.
Axiom proof_of_cards_solve_entail_wit_5_1 : cards_solve_entail_wit_5_1.
Axiom proof_of_cards_solve_entail_wit_5_2 : cards_solve_entail_wit_5_2.
Axiom proof_of_cards_solve_entail_wit_6_1 : cards_solve_entail_wit_6_1.
Axiom proof_of_cards_solve_entail_wit_6_2 : cards_solve_entail_wit_6_2.
Axiom proof_of_cards_solve_entail_wit_6_3 : cards_solve_entail_wit_6_3.
Axiom proof_of_cards_solve_entail_wit_6_4 : cards_solve_entail_wit_6_4.
Axiom proof_of_cards_solve_entail_wit_6_5 : cards_solve_entail_wit_6_5.
Axiom proof_of_cards_solve_entail_wit_7_1 : cards_solve_entail_wit_7_1.
Axiom proof_of_cards_solve_entail_wit_7_2 : cards_solve_entail_wit_7_2.
Axiom proof_of_cards_solve_entail_wit_7_3 : cards_solve_entail_wit_7_3.
Axiom proof_of_cards_solve_entail_wit_8_1 : cards_solve_entail_wit_8_1.
Axiom proof_of_cards_solve_entail_wit_8_2 : cards_solve_entail_wit_8_2.
Axiom proof_of_cards_solve_entail_wit_8_3 : cards_solve_entail_wit_8_3.
Axiom proof_of_cards_solve_entail_wit_9 : cards_solve_entail_wit_9.
Axiom proof_of_cards_solve_entail_wit_10_1 : cards_solve_entail_wit_10_1.
Axiom proof_of_cards_solve_entail_wit_10_2 : cards_solve_entail_wit_10_2.
Axiom proof_of_cards_solve_entail_wit_10_3 : cards_solve_entail_wit_10_3.
Axiom proof_of_cards_solve_entail_wit_10_4 : cards_solve_entail_wit_10_4.
Axiom proof_of_cards_solve_entail_wit_11 : cards_solve_entail_wit_11.
Axiom proof_of_cards_solve_entail_wit_12 : cards_solve_entail_wit_12.
Axiom proof_of_cards_solve_entail_wit_13 : cards_solve_entail_wit_13.
Axiom proof_of_cards_solve_entail_wit_14 : cards_solve_entail_wit_14.
Axiom proof_of_cards_solve_entail_wit_15 : cards_solve_entail_wit_15.
Axiom proof_of_cards_solve_entail_wit_16_1 : cards_solve_entail_wit_16_1.
Axiom proof_of_cards_solve_entail_wit_16_2 : cards_solve_entail_wit_16_2.
Axiom proof_of_cards_solve_entail_wit_16_3 : cards_solve_entail_wit_16_3.
Axiom proof_of_cards_solve_entail_wit_16_4 : cards_solve_entail_wit_16_4.
Axiom proof_of_cards_solve_entail_wit_16_5 : cards_solve_entail_wit_16_5.
Axiom proof_of_cards_solve_entail_wit_16_6 : cards_solve_entail_wit_16_6.
Axiom proof_of_cards_solve_entail_wit_16_7 : cards_solve_entail_wit_16_7.
Axiom proof_of_cards_solve_entail_wit_16_8 : cards_solve_entail_wit_16_8.
Axiom proof_of_cards_solve_entail_wit_16_9 : cards_solve_entail_wit_16_9.
Axiom proof_of_cards_solve_entail_wit_16_10 : cards_solve_entail_wit_16_10.
Axiom proof_of_cards_solve_entail_wit_16_11 : cards_solve_entail_wit_16_11.
Axiom proof_of_cards_solve_entail_wit_16_12 : cards_solve_entail_wit_16_12.
Axiom proof_of_cards_solve_entail_wit_17 : cards_solve_entail_wit_17.
Axiom proof_of_cards_solve_entail_wit_18 : cards_solve_entail_wit_18.
Axiom proof_of_cards_solve_entail_wit_19 : cards_solve_entail_wit_19.
Axiom proof_of_cards_solve_entail_wit_20 : cards_solve_entail_wit_20.
Axiom proof_of_cards_solve_entail_wit_21_1 : cards_solve_entail_wit_21_1.
Axiom proof_of_cards_solve_entail_wit_21_2 : cards_solve_entail_wit_21_2.
Axiom proof_of_cards_solve_entail_wit_21_3 : cards_solve_entail_wit_21_3.
Axiom proof_of_cards_solve_entail_wit_21_4 : cards_solve_entail_wit_21_4.
Axiom proof_of_cards_solve_entail_wit_21_5 : cards_solve_entail_wit_21_5.
Axiom proof_of_cards_solve_entail_wit_21_6 : cards_solve_entail_wit_21_6.
Axiom proof_of_cards_solve_entail_wit_21_7 : cards_solve_entail_wit_21_7.
Axiom proof_of_cards_solve_entail_wit_21_8 : cards_solve_entail_wit_21_8.
Axiom proof_of_cards_solve_entail_wit_21_9 : cards_solve_entail_wit_21_9.
Axiom proof_of_cards_solve_entail_wit_21_10 : cards_solve_entail_wit_21_10.
Axiom proof_of_cards_solve_entail_wit_21_11 : cards_solve_entail_wit_21_11.
Axiom proof_of_cards_solve_entail_wit_21_12 : cards_solve_entail_wit_21_12.
Axiom proof_of_cards_solve_entail_wit_21_13 : cards_solve_entail_wit_21_13.
Axiom proof_of_cards_solve_entail_wit_21_14 : cards_solve_entail_wit_21_14.
Axiom proof_of_cards_solve_entail_wit_21_15 : cards_solve_entail_wit_21_15.
Axiom proof_of_cards_solve_entail_wit_21_16 : cards_solve_entail_wit_21_16.
Axiom proof_of_cards_solve_entail_wit_21_17 : cards_solve_entail_wit_21_17.
Axiom proof_of_cards_solve_entail_wit_22 : cards_solve_entail_wit_22.
Axiom proof_of_cards_solve_entail_wit_23 : cards_solve_entail_wit_23.
Axiom proof_of_cards_solve_entail_wit_24 : cards_solve_entail_wit_24.
Axiom proof_of_cards_solve_return_wit_1 : cards_solve_return_wit_1.
Axiom proof_of_cards_solve_return_wit_2 : cards_solve_return_wit_2.
Axiom proof_of_cards_solve_partial_solve_wit_1 : cards_solve_partial_solve_wit_1.
Axiom proof_of_cards_solve_partial_solve_wit_2 : cards_solve_partial_solve_wit_2.
Axiom proof_of_cards_solve_partial_solve_wit_3 : cards_solve_partial_solve_wit_3.
Axiom proof_of_cards_solve_partial_solve_wit_4 : cards_solve_partial_solve_wit_4.
Axiom proof_of_cards_solve_partial_solve_wit_5 : cards_solve_partial_solve_wit_5.
Axiom proof_of_cards_solve_partial_solve_wit_6 : cards_solve_partial_solve_wit_6.
Axiom proof_of_cards_solve_partial_solve_wit_7 : cards_solve_partial_solve_wit_7.
Axiom proof_of_cards_solve_partial_solve_wit_8 : cards_solve_partial_solve_wit_8.
Axiom proof_of_cards_solve_partial_solve_wit_9 : cards_solve_partial_solve_wit_9.
Axiom proof_of_cards_solve_partial_solve_wit_10 : cards_solve_partial_solve_wit_10.
Axiom proof_of_cards_solve_partial_solve_wit_11 : cards_solve_partial_solve_wit_11.
Axiom proof_of_cards_solve_partial_solve_wit_12 : cards_solve_partial_solve_wit_12.
Axiom proof_of_cards_solve_partial_solve_wit_13 : cards_solve_partial_solve_wit_13.
Axiom proof_of_cards_solve_partial_solve_wit_14 : cards_solve_partial_solve_wit_14.
Axiom proof_of_cards_solve_partial_solve_wit_15 : cards_solve_partial_solve_wit_15.
Axiom proof_of_cards_solve_partial_solve_wit_16 : cards_solve_partial_solve_wit_16.
Axiom proof_of_cards_needed_safety_wit_1 : cards_needed_safety_wit_1.
Axiom proof_of_cards_needed_safety_wit_2 : cards_needed_safety_wit_2.
Axiom proof_of_cards_needed_safety_wit_3 : cards_needed_safety_wit_3.
Axiom proof_of_cards_needed_safety_wit_4 : cards_needed_safety_wit_4.
Axiom proof_of_cards_needed_safety_wit_5 : cards_needed_safety_wit_5.
Axiom proof_of_cards_needed_safety_wit_6 : cards_needed_safety_wit_6.
Axiom proof_of_cards_needed_safety_wit_7 : cards_needed_safety_wit_7.
Axiom proof_of_cards_needed_safety_wit_8 : cards_needed_safety_wit_8.
Axiom proof_of_cards_needed_safety_wit_9 : cards_needed_safety_wit_9.
Axiom proof_of_cards_needed_safety_wit_10 : cards_needed_safety_wit_10.
Axiom proof_of_cards_needed_return_wit_1 : cards_needed_return_wit_1.
Axiom proof_of_cards_needed_return_wit_2 : cards_needed_return_wit_2.
Axiom proof_of_cards_needed_return_wit_3 : cards_needed_return_wit_3.
Axiom proof_of_cards_needed_return_wit_4 : cards_needed_return_wit_4.
Axiom proof_of_cards_needed_return_wit_5 : cards_needed_return_wit_5.
Axiom proof_of_cards_needed_return_wit_6 : cards_needed_return_wit_6.
Axiom proof_of_cards_needed_return_wit_7 : cards_needed_return_wit_7.
Axiom proof_of_cards_needed_return_wit_8 : cards_needed_return_wit_8.
Axiom proof_of_cards_needed_return_wit_9 : cards_needed_return_wit_9.
Axiom proof_of_cards_needed_return_wit_10 : cards_needed_return_wit_10.
Axiom proof_of_cards_needed_return_wit_11 : cards_needed_return_wit_11.
Axiom proof_of_cards_needed_return_wit_12 : cards_needed_return_wit_12.
Axiom proof_of_cards_try_safety_wit_1 : cards_try_safety_wit_1.
Axiom proof_of_cards_try_safety_wit_2 : cards_try_safety_wit_2.
Axiom proof_of_cards_try_safety_wit_3 : cards_try_safety_wit_3.
Axiom proof_of_cards_try_safety_wit_4 : cards_try_safety_wit_4.
Axiom proof_of_cards_try_safety_wit_5 : cards_try_safety_wit_5.
Axiom proof_of_cards_try_safety_wit_6 : cards_try_safety_wit_6.
Axiom proof_of_cards_try_safety_wit_7 : cards_try_safety_wit_7.
Axiom proof_of_cards_try_safety_wit_8 : cards_try_safety_wit_8.
Axiom proof_of_cards_try_safety_wit_9 : cards_try_safety_wit_9.
Axiom proof_of_cards_try_safety_wit_10 : cards_try_safety_wit_10.
Axiom proof_of_cards_try_safety_wit_11 : cards_try_safety_wit_11.
Axiom proof_of_cards_try_safety_wit_12 : cards_try_safety_wit_12.
Axiom proof_of_cards_try_safety_wit_13 : cards_try_safety_wit_13.
Axiom proof_of_cards_try_safety_wit_14 : cards_try_safety_wit_14.
Axiom proof_of_cards_try_safety_wit_15 : cards_try_safety_wit_15.
Axiom proof_of_cards_try_safety_wit_16 : cards_try_safety_wit_16.
Axiom proof_of_cards_try_safety_wit_17 : cards_try_safety_wit_17.
Axiom proof_of_cards_try_entail_wit_1 : cards_try_entail_wit_1.
Axiom proof_of_cards_try_entail_wit_2 : cards_try_entail_wit_2.
Axiom proof_of_cards_try_entail_wit_3 : cards_try_entail_wit_3.
Axiom proof_of_cards_try_entail_wit_4 : cards_try_entail_wit_4.
Axiom proof_of_cards_try_entail_wit_5 : cards_try_entail_wit_5.
Axiom proof_of_cards_try_entail_wit_6 : cards_try_entail_wit_6.
Axiom proof_of_cards_try_entail_wit_7 : cards_try_entail_wit_7.
Axiom proof_of_cards_try_return_wit_1 : cards_try_return_wit_1.
Axiom proof_of_cards_try_return_wit_2 : cards_try_return_wit_2.
Axiom proof_of_cards_try_partial_solve_wit_1 : cards_try_partial_solve_wit_1.
Axiom proof_of_cards_try_partial_solve_wit_2 : cards_try_partial_solve_wit_2.
Axiom proof_of_cards_try_partial_solve_wit_3 : cards_try_partial_solve_wit_3.
Axiom proof_of_cards_try_partial_solve_wit_4 : cards_try_partial_solve_wit_4.
Axiom proof_of_cards_try_partial_solve_wit_5 : cards_try_partial_solve_wit_5.
Axiom proof_of_cards_try_partial_solve_wit_6 : cards_try_partial_solve_wit_6.
Axiom proof_of_cards_try_partial_solve_wit_7 : cards_try_partial_solve_wit_7.
Axiom proof_of_cards_try_partial_solve_wit_8 : cards_try_partial_solve_wit_8.
Axiom proof_of_cards_try_partial_solve_wit_9 : cards_try_partial_solve_wit_9.
Axiom proof_of_cards_try_try_body_entail_try_call : cards_try_try_body_entail_try_call.
Axiom proof_of_cards_solve_solve_body_entail_solve_call : cards_solve_solve_body_entail_solve_call.

End VC_Correct.
