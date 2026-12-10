From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32;  * i8.[8]], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (cursor: Z),
ALL (text: (@list Z)),
ALL (out_before: (@list (@list Z))),
HoareFun ([ * i8; i32; i32;  * i8.[8]], i32)%ctype
  (fun '((_ as s), ((_ as n), ((_ as k), (_ as out)))) =>
  (“ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ (((@Zlength (@list Z)) (out_before)) = (3 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8)) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 out_before )))
  (fun '((_ as s), ((_ as n), ((_ as k), (_ as out)))) retval =>
  (EX (out_spec: (@list (Z * Z)))  (out_after: (@list (@list Z))) ,
  “ (Spec cursor text out_spec ) ”
  &&  “ (SolverOutputBridge (3 * n ) out_spec retval out_before out_after ) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 out_after )))
  F.
End solver.
Module write_print.
Definition default : naive_C_Rules.Spec ([ * i8; i8], void)%ctype :=
  fun F =>
ALL (before: (@list Z)),
HoareFun ([ * i8; i8], void)%ctype
  (fun '((_ as dst), (_ as ch)) =>
  (“ (((@Zlength Z) (before)) = 8) ”
  &&  (CharArray.full dst 8 before )))
  (fun '((_ as dst), (_ as ch)) (_ : unit) =>
  (EX (after: (@list Z)) ,
  “ (((@Zlength Z) (after)) = 8) ”
  &&  “ (ActionSlotBridge (PrintAction (ch)) before after ) ”
  &&  (CharArray.full dst 8 after )))
  F.
End write_print.
Module write_right.
Definition default : naive_C_Rules.Spec ([ * i8], void)%ctype :=
  fun F =>
ALL (before: (@list Z)),
HoareFun ([ * i8], void)%ctype
  (fun dst =>
  (“ (((@Zlength Z) (before)) = 8) ”
  &&  (CharArray.full dst 8 before )))
  (fun dst (_ : unit) =>
  (EX (after: (@list Z)) ,
  “ (((@Zlength Z) (after)) = 8) ”
  &&  “ (ActionSlotBridge RightAction before after ) ”
  &&  (CharArray.full dst 8 after )))
  F.
End write_right.
Module write_left.
Definition default : naive_C_Rules.Spec ([ * i8], void)%ctype :=
  fun F =>
ALL (before: (@list Z)),
HoareFun ([ * i8], void)%ctype
  (fun dst =>
  (“ (((@Zlength Z) (before)) = 8) ”
  &&  (CharArray.full dst 8 before )))
  (fun dst (_ : unit) =>
  (EX (after: (@list Z)) ,
  “ (((@Zlength Z) (after)) = 8) ”
  &&  “ (ActionSlotBridge LeftAction before after ) ”
  &&  (CharArray.full dst 8 after )))
  F.
End write_left.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module write_print.
Definition default : Assertion :=
  func_ptr_spec ( &( "write_print" ) ) Specs.write_print.default.
End write_print.
Module write_right.
Definition default : Assertion :=
  func_ptr_spec ( &( "write_right" ) ) Specs.write_right.default.
End write_right.
Module write_left.
Definition default : Assertion :=
  func_ptr_spec ( &( "write_left" ) ) Specs.write_left.default.
End write_left.
End FnPtrSpec.

(*----- Function write_left -----*)

Definition write_left_safety_wit_1 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  (CharArray.full dst 8 before )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition write_left_safety_wit_2 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  (CharArray.full dst 8 before )
|--
  “ (76 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 76) ”
.

Definition write_left_safety_wit_3 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (0) (76) (before)) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition write_left_safety_wit_4 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (0) (76) (before)) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (69 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 69) ”
.

Definition write_left_safety_wit_5 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition write_left_safety_wit_6 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (70 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 70) ”
.

Definition write_left_safety_wit_7 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (2) (70) (((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition write_left_safety_wit_8 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (2) (70) (((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (84 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 84) ”
.

Definition write_left_safety_wit_9 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (3) (84) (((@replace_Znth Z) (2) (70) (((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition write_left_safety_wit_10 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (3) (84) (((@replace_Znth Z) (2) (70) (((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition write_left_return_wit_1 :=
(
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (4) (0) (((@replace_Znth Z) (3) (84) (((@replace_Znth Z) (2) (70) (((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))))))))) )
|--
  EX (after: (@list Z)) ,
  “ (((@Zlength Z) (after)) = 8) ”
  &&  “ (ActionSlotBridge LeftAction before after ) ”
  &&  (CharArray.full dst 8 after )
) \/
(
forall (before: (@list Z))  (PreH1 : (((@Zlength Z) (before)) = 8)),
  TT && emp 
|--
  “ (ActionSlotBridge LeftAction before ((@replace_Znth Z) (4) (0) (((@replace_Znth Z) (3) (84) (((@replace_Znth Z) (2) (70) (((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))))))))) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (4) (0) (((@replace_Znth Z) (3) (84) (((@replace_Znth Z) (2) (70) (((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))))))))))) = 8) ”
  &&  emp
).

Definition write_left_return_wit_1_split_goal_1 :=
forall (before: (@list Z))  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (ActionSlotBridge LeftAction before ((@replace_Znth Z) (4) (0) (((@replace_Znth Z) (3) (84) (((@replace_Znth Z) (2) (70) (((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))))))))) )
.

Definition write_left_return_wit_1_split_goal_2 :=
forall (before: (@list Z))  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (((@Zlength Z) (((@replace_Znth Z) (4) (0) (((@replace_Znth Z) (3) (84) (((@replace_Znth Z) (2) (70) (((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))))))))))) = 8)
.

Definition write_left_partial_solve_wit_1 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 before )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 0 0 8 before )
.

Definition write_left_partial_solve_wit_2 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (0) (76) (before)) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (1 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 1 0 8 ((@replace_Znth Z) (0) (76) (before)) )
.

Definition write_left_partial_solve_wit_3 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (2 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 2 0 8 ((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))) )
.

Definition write_left_partial_solve_wit_4 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (2) (70) (((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))))) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (3 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 3 0 8 ((@replace_Znth Z) (2) (70) (((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))))) )
.

Definition write_left_partial_solve_wit_5 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (3) (84) (((@replace_Znth Z) (2) (70) (((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))))))) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (4 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 4 0 8 ((@replace_Znth Z) (3) (84) (((@replace_Znth Z) (2) (70) (((@replace_Znth Z) (1) (69) (((@replace_Znth Z) (0) (76) (before)))))))) )
.

(*----- Function write_right -----*)

Definition write_right_safety_wit_1 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  (CharArray.full dst 8 before )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition write_right_safety_wit_2 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  (CharArray.full dst 8 before )
|--
  “ (82 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 82) ”
.

Definition write_right_safety_wit_3 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (0) (82) (before)) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition write_right_safety_wit_4 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (0) (82) (before)) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (73 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 73) ”
.

Definition write_right_safety_wit_5 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition write_right_safety_wit_6 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (71 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 71) ”
.

Definition write_right_safety_wit_7 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition write_right_safety_wit_8 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (72 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 72) ”
.

Definition write_right_safety_wit_9 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (3) (72) (((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition write_right_safety_wit_10 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (3) (72) (((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (84 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 84) ”
.

Definition write_right_safety_wit_11 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (72) (((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition write_right_safety_wit_12 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (72) (((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition write_right_return_wit_1 :=
(
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (5) (0) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (72) (((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))))))))) )
|--
  EX (after: (@list Z)) ,
  “ (((@Zlength Z) (after)) = 8) ”
  &&  “ (ActionSlotBridge RightAction before after ) ”
  &&  (CharArray.full dst 8 after )
) \/
(
forall (before: (@list Z))  (PreH1 : (((@Zlength Z) (before)) = 8)),
  TT && emp 
|--
  “ (ActionSlotBridge RightAction before ((@replace_Znth Z) (5) (0) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (72) (((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))))))))) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (5) (0) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (72) (((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))))))))))) = 8) ”
  &&  emp
).

Definition write_right_return_wit_1_split_goal_1 :=
forall (before: (@list Z))  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (ActionSlotBridge RightAction before ((@replace_Znth Z) (5) (0) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (72) (((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))))))))) )
.

Definition write_right_return_wit_1_split_goal_2 :=
forall (before: (@list Z))  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (((@Zlength Z) (((@replace_Znth Z) (5) (0) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (72) (((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))))))))))) = 8)
.

Definition write_right_partial_solve_wit_1 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 before )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 0 0 8 before )
.

Definition write_right_partial_solve_wit_2 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (0) (82) (before)) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (1 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 1 0 8 ((@replace_Znth Z) (0) (82) (before)) )
.

Definition write_right_partial_solve_wit_3 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (2 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 2 0 8 ((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))) )
.

Definition write_right_partial_solve_wit_4 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (3 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 3 0 8 ((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))) )
.

Definition write_right_partial_solve_wit_5 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (3) (72) (((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))))) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (4 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 4 0 8 ((@replace_Znth Z) (3) (72) (((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))))) )
.

Definition write_right_partial_solve_wit_6 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (72) (((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))))))) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (5 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 5 0 8 ((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (72) (((@replace_Znth Z) (2) (71) (((@replace_Znth Z) (1) (73) (((@replace_Znth Z) (0) (82) (before)))))))))) )
.

(*----- Function write_print -----*)

Definition write_print_safety_wit_1 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "ch" ) )) # Char  |-> ch)
  **  (CharArray.full dst 8 before )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition write_print_safety_wit_2 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "ch" ) )) # Char  |-> ch)
  **  (CharArray.full dst 8 before )
|--
  “ (80 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 80) ”
.

Definition write_print_safety_wit_3 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (0) (80) (before)) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "ch" ) )) # Char  |-> ch)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition write_print_safety_wit_4 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (0) (80) (before)) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "ch" ) )) # Char  |-> ch)
|--
  “ (82 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 82) ”
.

Definition write_print_safety_wit_5 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "ch" ) )) # Char  |-> ch)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition write_print_safety_wit_6 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "ch" ) )) # Char  |-> ch)
|--
  “ (73 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 73) ”
.

Definition write_print_safety_wit_7 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "ch" ) )) # Char  |-> ch)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition write_print_safety_wit_8 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "ch" ) )) # Char  |-> ch)
|--
  “ (78 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 78) ”
.

Definition write_print_safety_wit_9 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "ch" ) )) # Char  |-> ch)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition write_print_safety_wit_10 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "ch" ) )) # Char  |-> ch)
|--
  “ (84 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 84) ”
.

Definition write_print_safety_wit_11 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "ch" ) )) # Char  |-> ch)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition write_print_safety_wit_12 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "ch" ) )) # Char  |-> ch)
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition write_print_safety_wit_13 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (5) (32) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "ch" ) )) # Char  |-> ch)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition write_print_safety_wit_14 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (6) (ch) (((@replace_Znth Z) (5) (32) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "ch" ) )) # Char  |-> ch)
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition write_print_safety_wit_15 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (6) (ch) (((@replace_Znth Z) (5) (32) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "ch" ) )) # Char  |-> ch)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition write_print_return_wit_1 :=
(
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (7) (0) (((@replace_Znth Z) (6) (ch) (((@replace_Znth Z) (5) (32) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))))))))) )
|--
  EX (after: (@list Z)) ,
  “ (((@Zlength Z) (after)) = 8) ”
  &&  “ (ActionSlotBridge (PrintAction (ch)) before after ) ”
  &&  (CharArray.full dst 8 after )
) \/
(
forall (before: (@list Z)) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  TT && emp 
|--
  “ (ActionSlotBridge (PrintAction (ch)) before ((@replace_Znth Z) (7) (0) (((@replace_Znth Z) (6) (ch) (((@replace_Znth Z) (5) (32) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))))))))) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (7) (0) (((@replace_Znth Z) (6) (ch) (((@replace_Znth Z) (5) (32) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))))))))))) = 8) ”
  &&  emp
).

Definition write_print_return_wit_1_split_goal_1 :=
forall (before: (@list Z)) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (ActionSlotBridge (PrintAction (ch)) before ((@replace_Znth Z) (7) (0) (((@replace_Znth Z) (6) (ch) (((@replace_Znth Z) (5) (32) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))))))))) )
.

Definition write_print_return_wit_1_split_goal_2 :=
forall (before: (@list Z)) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (((@Zlength Z) (((@replace_Znth Z) (7) (0) (((@replace_Znth Z) (6) (ch) (((@replace_Znth Z) (5) (32) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))))))))))) = 8)
.

Definition write_print_partial_solve_wit_1 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 before )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 0 0 8 before )
.

Definition write_print_partial_solve_wit_2 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (0) (80) (before)) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (1 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 1 0 8 ((@replace_Znth Z) (0) (80) (before)) )
.

Definition write_print_partial_solve_wit_3 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (2 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 2 0 8 ((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))) )
.

Definition write_print_partial_solve_wit_4 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (3 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 3 0 8 ((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))) )
.

Definition write_print_partial_solve_wit_5 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (4 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 4 0 8 ((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))) )
.

Definition write_print_partial_solve_wit_6 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (5 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 5 0 8 ((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))) )
.

Definition write_print_partial_solve_wit_7 :=
forall (before: (@list Z)) (dst: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (5) (32) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))))) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (6 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 6 0 8 ((@replace_Znth Z) (5) (32) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))))) )
.

Definition write_print_partial_solve_wit_8 :=
forall (before: (@list Z)) (dst: Z) (ch: Z)  (PreH1 : (((@Zlength Z) (before)) = 8)),
  (CharArray.full dst 8 ((@replace_Znth Z) (6) (ch) (((@replace_Znth Z) (5) (32) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))))))) )
|--
  “ (((@Zlength Z) (before)) = 8) ”
  &&  (((dst + (7 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dst 7 0 8 ((@replace_Znth Z) (6) (ch) (((@replace_Znth Z) (5) (32) (((@replace_Znth Z) (4) (84) (((@replace_Znth Z) (3) (78) (((@replace_Znth Z) (2) (73) (((@replace_Znth Z) (1) (82) (((@replace_Znth Z) (0) (80) (before)))))))))))))) )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : (((@Zlength (@list Z)) (out_before)) = (3 * n ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8))),
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 out_before )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : (((@Zlength (@list Z)) (out_before)) = (3 * n ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8))),
  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 out_before )
|--
  “ ((n - k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - k )) ”
.

Definition solver_safety_wit_3 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : (((@Zlength (@list Z)) (out_before)) = (3 * n ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8))),
  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 out_before )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : (((@Zlength (@list Z)) (out_before)) = (3 * n ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8))),
  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 out_before )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) <= (n - k ))) (PreH9 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH10 : (1 <= p)) (PreH11 : (p <= k)) (PreH12 : (0 <= t)) (PreH13 : (t < (3 * n ))) (PreH14 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH15 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH16 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) <= (n - k ))) (PreH9 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH10 : (1 < p)) (PreH11 : (p <= k)) (PreH12 : (0 <= t)) (PreH13 : (t < (3 * n ))) (PreH14 : (0 <= (t + 1 ))) (PreH15 : ((t + 1 ) < (3 * n ))) (PreH16 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH17 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH18 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH20 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) <= (n - k ))) (PreH11 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH12 : (1 < p)) (PreH13 : (p <= k)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ ((t + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) <= (n - k ))) (PreH11 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH12 : (1 < p)) (PreH13 : (p <= k)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) <= (n - k ))) (PreH11 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH12 : (1 < p)) (PreH13 : (p <= k)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ ((p - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p - 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) <= (n - k ))) (PreH11 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH12 : (1 < p)) (PreH13 : (p <= k)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p <= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) <= (n - k ))) (PreH10 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) <= (n - k ))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : (0 <= t)) (PreH12 : (t < (3 * n ))) (PreH13 : (0 <= (t + 1 ))) (PreH14 : ((t + 1 ) < (3 * n ))) (PreH15 : ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH16 : ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n ))) (PreH17 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH18 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH19 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH21 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ ((p - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p - 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) <= (n - k ))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : (0 <= t)) (PreH12 : (t < (3 * n ))) (PreH13 : (0 <= (t + 1 ))) (PreH14 : ((t + 1 ) < (3 * n ))) (PreH15 : ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH16 : ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n ))) (PreH17 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH18 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH19 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH21 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_14 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) <= (n - k ))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : (0 <= t)) (PreH12 : (t < (3 * n ))) (PreH13 : (0 <= (t + 1 ))) (PreH14 : ((t + 1 ) < (3 * n ))) (PreH15 : ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH16 : ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n ))) (PreH17 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH18 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH19 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH21 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) <= (n - k ))) (PreH11 : (1 <= p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH18 : ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH20 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH21 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH22 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH23 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ ((t + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) <= (n - k ))) (PreH11 : (1 <= p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH18 : ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH20 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH21 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH22 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH23 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_17 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) <= (n - k ))) (PreH9 : (1 <= p)) (PreH10 : (p < n)) (PreH11 : (0 <= t)) (PreH12 : (t < (3 * n ))) (PreH13 : (0 <= (t + 1 ))) (PreH14 : ((t + 1 ) < (3 * n ))) (PreH15 : ((t + (2 * (n - p ) ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH17 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH18 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH20 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_18 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) <= (n - k ))) (PreH11 : (1 <= p)) (PreH12 : (p < n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((t + (2 * (n - p ) ) ) < (3 * n ))) (PreH18 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH19 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH20 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ ((t + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) <= (n - k ))) (PreH11 : (1 <= p)) (PreH12 : (p < n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((t + (2 * (n - p ) ) ) < (3 * n ))) (PreH18 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH19 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH20 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) <= (n - k ))) (PreH11 : (1 <= p)) (PreH12 : (p < n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((t + (2 * (n - p ) ) ) < (3 * n ))) (PreH18 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH19 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH20 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) <= (n - k ))) (PreH11 : (1 <= p)) (PreH12 : (p < n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((t + (2 * (n - p ) ) ) < (3 * n ))) (PreH18 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH19 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH20 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (p >= n)) (PreH2 : (((@Zlength Z) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1 ) <= (n - k ))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH19 : ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n ))) (PreH20 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH21 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH22 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH24 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (p >= n)) (PreH2 : (((@Zlength Z) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1 ) <= (n - k ))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH19 : ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n ))) (PreH20 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH21 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH22 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH24 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) > (n - k ))) (PreH9 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH10 : (k <= p)) (PreH11 : (p < n)) (PreH12 : (0 <= t)) (PreH13 : (t < (3 * n ))) (PreH14 : (0 <= (t + 1 ))) (PreH15 : ((t + 1 ) < (3 * n ))) (PreH16 : (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH17 : (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p)))))) (PreH18 : (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows )) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH20 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_25 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) > (n - k ))) (PreH11 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH12 : (k <= p)) (PreH13 : (p < n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ ((t + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition solver_safety_wit_26 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) > (n - k ))) (PreH11 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH12 : (k <= p)) (PreH13 : (p < n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_27 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) > (n - k ))) (PreH11 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH12 : (k <= p)) (PreH13 : (p < n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solver_safety_wit_28 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) > (n - k ))) (PreH11 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH12 : (k <= p)) (PreH13 : (p < n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_29 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) > (n - k ))) (PreH9 : (0 <= p)) (PreH10 : (p <= n)) (PreH11 : (0 <= t)) (PreH12 : (t < (3 * n ))) (PreH13 : ((p > 0) -> ((t + ((2 * p ) - 1 ) ) < (3 * n )))) (PreH14 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH15 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH16 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_30 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) > (n - k ))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : (0 <= t)) (PreH12 : (t < (3 * n ))) (PreH13 : (0 <= (t + 1 ))) (PreH14 : ((t + 1 ) < (3 * n ))) (PreH15 : ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH16 : ((t + ((2 * p ) - 1 ) ) < (3 * n ))) (PreH17 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH18 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH19 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH21 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ ((p - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p - 1 )) ”
.

Definition solver_safety_wit_31 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) > (n - k ))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : (0 <= t)) (PreH12 : (t < (3 * n ))) (PreH13 : (0 <= (t + 1 ))) (PreH14 : ((t + 1 ) < (3 * n ))) (PreH15 : ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH16 : ((t + ((2 * p ) - 1 ) ) < (3 * n ))) (PreH17 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH18 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH19 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH21 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_32 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) > (n - k ))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : (0 <= t)) (PreH12 : (t < (3 * n ))) (PreH13 : (0 <= (t + 1 ))) (PreH14 : ((t + 1 ) < (3 * n ))) (PreH15 : ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH16 : ((t + ((2 * p ) - 1 ) ) < (3 * n ))) (PreH17 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH18 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH19 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH21 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_33 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) > (n - k ))) (PreH11 : (1 <= p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH18 : ((t + ((2 * p ) - 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH20 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH21 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH22 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH23 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ ((t + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition solver_safety_wit_34 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) > (n - k ))) (PreH11 : (1 <= p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH18 : ((t + ((2 * p ) - 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH20 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH21 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH22 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH23 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_35 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) > (n - k ))) (PreH11 : (1 <= p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH18 : ((t + ((2 * p ) - 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH20 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH21 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH22 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH23 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_36 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) > (n - k ))) (PreH9 : (1 < p)) (PreH10 : (p <= n)) (PreH11 : (0 <= t)) (PreH12 : (t < (3 * n ))) (PreH13 : (0 <= (t + 1 ))) (PreH14 : ((t + 1 ) < (3 * n ))) (PreH15 : ((t + (2 * (p - 1 ) ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH17 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH18 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH20 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_37 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) > (n - k ))) (PreH11 : (1 < p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((t + (2 * (p - 1 ) ) ) < (3 * n ))) (PreH18 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH19 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH20 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ ((t + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition solver_safety_wit_38 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) > (n - k ))) (PreH11 : (1 < p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((t + (2 * (p - 1 ) ) ) < (3 * n ))) (PreH18 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH19 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH20 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_39 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) > (n - k ))) (PreH11 : (1 < p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((t + (2 * (p - 1 ) ) ) < (3 * n ))) (PreH18 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH19 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH20 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ ((p - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p - 1 )) ”
.

Definition solver_safety_wit_40 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) > (n - k ))) (PreH11 : (1 < p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((t + (2 * (p - 1 ) ) ) < (3 * n ))) (PreH18 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH19 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH20 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_41 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (p <= 1)) (PreH2 : (((@Zlength Z) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1 ) > (n - k ))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH19 : ((t + ((2 * p ) - 1 ) ) < (3 * n ))) (PreH20 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH21 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH22 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH24 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ ((p - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p - 1 )) ”
.

Definition solver_safety_wit_42 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (p <= 1)) (PreH2 : (((@Zlength Z) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1 ) > (n - k ))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH19 : ((t + ((2 * p ) - 1 ) ) < (3 * n ))) (PreH20 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH21 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH22 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH24 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : ((k - 1 ) <= (n - k ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (@list Z)) (out_before)) = (3 * n ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8))),
  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 out_before )
|--
  EX (rows: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= k) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < (3 * n )) ”
  &&  “ (((0 + (k - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n )) ”
  &&  “ (0 = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (k))))) ”
  &&  “ (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (k)) 0 out_before rows ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8)) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z)  `(Inhabited (@list Z)) (PreH1 : ((k - 1 ) <= (n - k ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (@list Z)) (out_before)) = (3 * n ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8))),
  TT && emp 
|--
  “ (SolverOutputBridge (3 * n ) (LeftWalkPlan (cursor) (cursor)) 0 out_before out_before ) ”
  &&  “ (0 = ((@Zlength (Z * Z)) ((LeftWalkPlan (cursor) (cursor))))) ”
  &&  “ (Spec cursor text (LeftFirstPlan (cursor) (text)) ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z)  `(Inhabited (@list Z)) (PreH1 : ((k - 1 ) <= (n - k ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (@list Z)) (out_before)) = (3 * n ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8))),
  (SolverOutputBridge (3 * n ) (LeftWalkPlan (cursor) (cursor)) 0 out_before out_before )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z)  `(Inhabited (@list Z)) (PreH1 : ((k - 1 ) <= (n - k ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (@list Z)) (out_before)) = (3 * n ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8))),
  (0 = ((@Zlength (Z * Z)) ((LeftWalkPlan (cursor) (cursor)))))
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z)  `(Inhabited (@list Z)) (PreH1 : ((k - 1 ) <= (n - k ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (@list Z)) (out_before)) = (3 * n ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8))),
  (Spec cursor text (LeftFirstPlan (cursor) (text)) )
.

Definition solver_entail_wit_2 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p > 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) <= (n - k ))) (PreH10 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (1 < p) ”
  &&  “ (p <= k) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p))))) ”
  &&  “ (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows_2 inhabitant))) = 8) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows_2 )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows_2 inhabitant) )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p > 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) <= (n - k ))) (PreH10 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (CharArray2.full out (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (1 < p) ”
  &&  “ (p <= k) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p))))) ”
  &&  “ (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows_2 inhabitant))) = 8) ”
  &&  (CharArray2.missing_i out t 0 (3 * n ) 8 rows_2 )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows_2 inhabitant) )
).

Definition solver_entail_wit_3 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) <= (n - k ))) (PreH11 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH12 : (1 < p)) (PreH13 : (p <= k)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (1 <= (p - 1 )) ”
  &&  “ ((p - 1 ) <= k) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ ((((t + 1 ) + ((p - 1 ) - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n )) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) ((p - 1 )))))) ”
  &&  “ (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) ((p - 1 ))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows_2 )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) <= (n - k ))) (PreH11 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH12 : (1 < p)) (PreH13 : (p <= k)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (1 <= (p - 1 )) ”
  &&  “ ((p - 1 ) <= k) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ ((((t + 1 ) + ((p - 1 ) - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n )) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) ((p - 1 )))))) ”
  &&  “ (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) ((p - 1 ))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  (CharArray2.full out (3 * n ) 8 rows_2 )
).

Definition solver_entail_wit_4 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p <= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) <= (n - k ))) (PreH10 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ ((1 <= n) -> ((t + ((2 * (n - 1 ) ) + 1 ) ) < (3 * n ))) ”
  &&  “ (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (1))))))) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (1)))) t out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows_2 )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p <= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) <= (n - k ))) (PreH10 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  TT && emp 
|--
  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (cursor) (1))) ((ForwardSweepPlan (text) (1)))) t out_before rows ) ”
  &&  “ (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (cursor) (1))) ((ForwardSweepPlan (text) (1))))))) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p <= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) <= (n - k ))) (PreH10 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (cursor) (1))) ((ForwardSweepPlan (text) (1)))) t out_before rows )
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p <= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) <= (n - k ))) (PreH10 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (cursor) (1))) ((ForwardSweepPlan (text) (1)))))))
.

Definition solver_entail_wit_5 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p <= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) <= (n - k ))) (PreH10 : (1 <= p)) (PreH11 : (p <= (n + 1 ))) (PreH12 : (0 <= t)) (PreH13 : (t < (3 * n ))) (PreH14 : ((p <= n) -> ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n )))) (PreH15 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH16 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH17 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= n) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n )))) ”
  &&  “ ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))))) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows_2 inhabitant))) = 8) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows_2 )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows_2 inhabitant) )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p <= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) <= (n - k ))) (PreH10 : (1 <= p)) (PreH11 : (p <= (n + 1 ))) (PreH12 : (0 <= t)) (PreH13 : (t < (3 * n ))) (PreH14 : ((p <= n) -> ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n )))) (PreH15 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH16 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH17 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (CharArray2.full out (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= n) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n )))) ”
  &&  “ ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))))) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows_2 inhabitant))) = 8) ”
  &&  (CharArray2.missing_i out t 0 (3 * n ) 8 rows_2 )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows_2 inhabitant) )
).

Definition solver_entail_wit_6 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (p < n)) (PreH2 : (((@Zlength Z) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1 ) <= (n - k ))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH19 : ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n ))) (PreH20 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH21 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH22 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH24 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (1 <= p) ”
  &&  “ (p < n) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (0 <= ((t + 1 ) + 1 )) ”
  &&  “ (((t + 1 ) + 1 ) < (3 * n )) ”
  &&  “ (((t + 1 ) + (2 * (n - p ) ) ) < (3 * n )) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z))))))))) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth (t + 1 ) rows_2 inhabitant))) = 8) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.missing_i out (t + 1 ) 0 (3 * n ) 8 rows_2 )
  **  (CharArray.full ((out + ((t + 1 ) * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth (t + 1 ) rows_2 inhabitant) )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (p < n)) (PreH2 : (((@Zlength Z) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1 ) <= (n - k ))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH19 : ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n ))) (PreH20 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH21 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH22 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH24 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (1 <= p) ”
  &&  “ (p < n) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (0 <= ((t + 1 ) + 1 )) ”
  &&  “ (((t + 1 ) + 1 ) < (3 * n )) ”
  &&  “ (((t + 1 ) + (2 * (n - p ) ) ) < (3 * n )) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z))))))))) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth (t + 1 ) rows_2 inhabitant))) = 8) ”
  &&  (CharArray2.missing_i out (t + 1 ) 0 (3 * n ) 8 rows_2 )
  **  (CharArray.full ((out + ((t + 1 ) * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth (t + 1 ) rows_2 inhabitant) )
).

Definition solver_entail_wit_7_1 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) <= (n - k ))) (PreH11 : (1 <= p)) (PreH12 : (p < n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((t + (2 * (n - p ) ) ) < (3 * n ))) (PreH18 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH19 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH20 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (1 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (((p + 1 ) <= n) -> (((t + 1 ) + ((2 * (n - (p + 1 ) ) ) + 1 ) ) < (3 * n ))) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) ((p + 1 )))))))) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) ((p + 1 ))))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows_2 )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) <= (n - k ))) (PreH11 : (1 <= p)) (PreH12 : (p < n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((t + (2 * (n - p ) ) ) < (3 * n ))) (PreH18 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH19 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH20 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (1 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (((p + 1 ) <= n) -> (((t + 1 ) + ((2 * (n - (p + 1 ) ) ) + 1 ) ) < (3 * n ))) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) ((p + 1 )))))))) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) ((p + 1 ))))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  (CharArray2.full out (3 * n ) 8 rows_2 )
).

Definition solver_entail_wit_7_2 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (p >= n)) (PreH2 : (((@Zlength Z) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1 ) <= (n - k ))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH19 : ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n ))) (PreH20 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH21 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH22 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH24 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (1 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (((p + 1 ) <= n) -> (((t + 1 ) + ((2 * (n - (p + 1 ) ) ) + 1 ) ) < (3 * n ))) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) ((p + 1 )))))))) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) ((p + 1 ))))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows_2 )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (p >= n)) (PreH2 : (((@Zlength Z) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1 ) <= (n - k ))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH19 : ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n ))) (PreH20 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH21 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH22 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH24 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (1 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (((p + 1 ) <= n) -> (((t + 1 ) + ((2 * (n - (p + 1 ) ) ) + 1 ) ) < (3 * n ))) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) ((p + 1 )))))))) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) ((p + 1 ))))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  (CharArray2.full out (3 * n ) 8 rows_2 )
).

Definition solver_entail_wit_8 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : ((k - 1 ) > (n - k ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (@list Z)) (out_before)) = (3 * n ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8))),
  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 out_before )
|--
  EX (rows: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (k <= k) ”
  &&  “ (k <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < (3 * n )) ”
  &&  “ (((0 + (n - k ) ) + ((2 * n ) - 1 ) ) < (3 * n )) ”
  &&  “ (0 = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (k))))) ”
  &&  “ (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (k)) 0 out_before rows ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8)) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z)  `(Inhabited (@list Z)) (PreH1 : ((k - 1 ) > (n - k ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (@list Z)) (out_before)) = (3 * n ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8))),
  TT && emp 
|--
  “ (SolverOutputBridge (3 * n ) (RightWalkPlan (cursor) (cursor)) 0 out_before out_before ) ”
  &&  “ (0 = ((@Zlength (Z * Z)) ((RightWalkPlan (cursor) (cursor))))) ”
  &&  “ (Spec cursor text (RightFirstPlan (cursor) (text)) ) ”
  &&  emp
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z)  `(Inhabited (@list Z)) (PreH1 : ((k - 1 ) > (n - k ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (@list Z)) (out_before)) = (3 * n ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8))),
  (SolverOutputBridge (3 * n ) (RightWalkPlan (cursor) (cursor)) 0 out_before out_before )
.

Definition solver_entail_wit_8_split_goal_2 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z)  `(Inhabited (@list Z)) (PreH1 : ((k - 1 ) > (n - k ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (@list Z)) (out_before)) = (3 * n ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8))),
  (0 = ((@Zlength (Z * Z)) ((RightWalkPlan (cursor) (cursor)))))
.

Definition solver_entail_wit_8_split_goal_3 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z)  `(Inhabited (@list Z)) (PreH1 : ((k - 1 ) > (n - k ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (@list Z)) (out_before)) = (3 * n ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8))),
  (Spec cursor text (RightFirstPlan (cursor) (text)) )
.

Definition solver_entail_wit_9 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) > (n - k ))) (PreH10 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (k <= p) ”
  &&  “ (p < n) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p))))) ”
  &&  “ (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows_2 inhabitant))) = 8) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows_2 )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows_2 inhabitant) )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) > (n - k ))) (PreH10 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (CharArray2.full out (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (k <= p) ”
  &&  “ (p < n) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p))))) ”
  &&  “ (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows_2 inhabitant))) = 8) ”
  &&  (CharArray2.missing_i out t 0 (3 * n ) 8 rows_2 )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows_2 inhabitant) )
).

Definition solver_entail_wit_10 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) > (n - k ))) (PreH11 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH12 : (k <= p)) (PreH13 : (p < n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (k <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= n) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ ((((t + 1 ) + (n - (p + 1 ) ) ) + ((2 * n ) - 1 ) ) < (3 * n )) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) ((RightWalkPlan (k) ((p + 1 )))))) ”
  &&  “ (SolverOutputBridge (3 * n ) (RightWalkPlan (k) ((p + 1 ))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows_2 )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) > (n - k ))) (PreH11 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH12 : (k <= p)) (PreH13 : (p < n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH19 : (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (k <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= n) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ ((((t + 1 ) + (n - (p + 1 ) ) ) + ((2 * n ) - 1 ) ) < (3 * n )) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) ((RightWalkPlan (k) ((p + 1 )))))) ”
  &&  “ (SolverOutputBridge (3 * n ) (RightWalkPlan (k) ((p + 1 ))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  (CharArray2.full out (3 * n ) 8 rows_2 )
).

Definition solver_entail_wit_11 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) > (n - k ))) (PreH10 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ ((n > 0) -> ((t + ((2 * n ) - 1 ) ) < (3 * n ))) ”
  &&  “ (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (n))))))) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (n)))) t out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows_2 )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) > (n - k ))) (PreH10 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  TT && emp 
|--
  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (cursor) (n))) ((BackwardSweepPlan (text) (n)))) t out_before rows ) ”
  &&  “ (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (cursor) (n))) ((BackwardSweepPlan (text) (n))))))) ”
  &&  emp
).

Definition solver_entail_wit_11_split_goal_1 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) > (n - k ))) (PreH10 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (cursor) (n))) ((BackwardSweepPlan (text) (n)))) t out_before rows )
.

Definition solver_entail_wit_11_split_goal_2 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) > (n - k ))) (PreH10 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (cursor) (n))) ((BackwardSweepPlan (text) (n)))))))
.

Definition solver_entail_wit_12 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p >= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) > (n - k ))) (PreH10 : (0 <= p)) (PreH11 : (p <= n)) (PreH12 : (0 <= t)) (PreH13 : (t < (3 * n ))) (PreH14 : ((p > 0) -> ((t + ((2 * p ) - 1 ) ) < (3 * n )))) (PreH15 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH16 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH17 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= n) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n )))) ”
  &&  “ ((t + ((2 * p ) - 1 ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))))) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows_2 inhabitant))) = 8) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows_2 )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows_2 inhabitant) )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p >= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) > (n - k ))) (PreH10 : (0 <= p)) (PreH11 : (p <= n)) (PreH12 : (0 <= t)) (PreH13 : (t < (3 * n ))) (PreH14 : ((p > 0) -> ((t + ((2 * p ) - 1 ) ) < (3 * n )))) (PreH15 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH16 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH17 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (CharArray2.full out (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= n) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n )))) ”
  &&  “ ((t + ((2 * p ) - 1 ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))))) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows_2 inhabitant))) = 8) ”
  &&  (CharArray2.missing_i out t 0 (3 * n ) 8 rows_2 )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows_2 inhabitant) )
).

Definition solver_entail_wit_13 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (p > 1)) (PreH2 : (((@Zlength Z) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1 ) > (n - k ))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH19 : ((t + ((2 * p ) - 1 ) ) < (3 * n ))) (PreH20 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH21 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH22 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH24 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (1 < p) ”
  &&  “ (p <= n) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (0 <= ((t + 1 ) + 1 )) ”
  &&  “ (((t + 1 ) + 1 ) < (3 * n )) ”
  &&  “ (((t + 1 ) + (2 * (p - 1 ) ) ) < (3 * n )) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z))))))))) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth (t + 1 ) rows_2 inhabitant))) = 8) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.missing_i out (t + 1 ) 0 (3 * n ) 8 rows_2 )
  **  (CharArray.full ((out + ((t + 1 ) * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth (t + 1 ) rows_2 inhabitant) )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (p > 1)) (PreH2 : (((@Zlength Z) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1 ) > (n - k ))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH19 : ((t + ((2 * p ) - 1 ) ) < (3 * n ))) (PreH20 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH21 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH22 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH24 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (1 < p) ”
  &&  “ (p <= n) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (0 <= ((t + 1 ) + 1 )) ”
  &&  “ (((t + 1 ) + 1 ) < (3 * n )) ”
  &&  “ (((t + 1 ) + (2 * (p - 1 ) ) ) < (3 * n )) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z))))))))) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth (t + 1 ) rows_2 inhabitant))) = 8) ”
  &&  (CharArray2.missing_i out (t + 1 ) 0 (3 * n ) 8 rows_2 )
  **  (CharArray.full ((out + ((t + 1 ) * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth (t + 1 ) rows_2 inhabitant) )
).

Definition solver_entail_wit_14_1 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) > (n - k ))) (PreH11 : (1 < p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((t + (2 * (p - 1 ) ) ) < (3 * n ))) (PreH18 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH19 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH20 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (0 <= (p - 1 )) ”
  &&  “ ((p - 1 ) <= n) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (((p - 1 ) > 0) -> (((t + 1 ) + ((2 * (p - 1 ) ) - 1 ) ) < (3 * n ))) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) ((p - 1 )))))))) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) ((p - 1 ))))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows_2 )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows inhabitant) after )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1 ) > (n - k ))) (PreH11 : (1 < p)) (PreH12 : (p <= n)) (PreH13 : (0 <= t)) (PreH14 : (t < (3 * n ))) (PreH15 : (0 <= (t + 1 ))) (PreH16 : ((t + 1 ) < (3 * n ))) (PreH17 : ((t + (2 * (p - 1 ) ) ) < (3 * n ))) (PreH18 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH19 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH20 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH22 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (0 <= (p - 1 )) ”
  &&  “ ((p - 1 ) <= n) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (((p - 1 ) > 0) -> (((t + 1 ) + ((2 * (p - 1 ) ) - 1 ) ) < (3 * n ))) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) ((p - 1 )))))))) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) ((p - 1 ))))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  (CharArray2.full out (3 * n ) 8 rows_2 )
).

Definition solver_entail_wit_14_2 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (p <= 1)) (PreH2 : (((@Zlength Z) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1 ) > (n - k ))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH19 : ((t + ((2 * p ) - 1 ) ) < (3 * n ))) (PreH20 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH21 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH22 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH24 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (0 <= (p - 1 )) ”
  &&  “ ((p - 1 ) <= n) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (((p - 1 ) > 0) -> (((t + 1 ) + ((2 * (p - 1 ) ) - 1 ) ) < (3 * n ))) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) ((p - 1 )))))))) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) ((p - 1 ))))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows_2 )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z) (after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (p <= 1)) (PreH2 : (((@Zlength Z) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1 ) text 0))) (Znth t rows inhabitant) after )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1 ) > (n - k ))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : (0 <= t)) (PreH15 : (t < (3 * n ))) (PreH16 : (0 <= (t + 1 ))) (PreH17 : ((t + 1 ) < (3 * n ))) (PreH18 : ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH19 : ((t + ((2 * p ) - 1 ) ) < (3 * n ))) (PreH20 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH21 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH22 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH24 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 after )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (0 <= (p - 1 )) ”
  &&  “ ((p - 1 ) <= n) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (((p - 1 ) > 0) -> (((t + 1 ) + ((2 * (p - 1 ) ) - 1 ) ) < (3 * n ))) ”
  &&  “ ((t + 1 ) = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) ((p - 1 )))))))) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) ((p - 1 ))))) (t + 1 ) out_before rows_2 ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows_2 inhabitant))) = 8)) ”
  &&  (CharArray2.full out (3 * n ) 8 rows_2 )
).

Definition solver_return_wit_1 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p > n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) <= (n - k ))) (PreH10 : (1 <= p)) (PreH11 : (p <= (n + 1 ))) (PreH12 : (0 <= t)) (PreH13 : (t < (3 * n ))) (PreH14 : ((p <= n) -> ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n )))) (PreH15 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH16 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH17 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows )
|--
  EX (out_spec: (@list (Z * Z)))  (out_after: (@list (@list Z))) ,
  “ (Spec cursor text out_spec ) ”
  &&  “ (SolverOutputBridge (3 * n ) out_spec t out_before out_after ) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 out_after )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p > n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) <= (n - k ))) (PreH10 : (1 <= p)) (PreH11 : (p <= (n + 1 ))) (PreH12 : (0 <= t)) (PreH13 : (t < (3 * n ))) (PreH14 : ((p <= n) -> ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n )))) (PreH15 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH16 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH17 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  TT && emp 
|--
  EX (out_spec: (@list (Z * Z))) ,
  “ (Spec cursor text out_spec ) ”
  &&  “ (SolverOutputBridge (3 * ((@Zlength Z) (text)) ) out_spec ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))) out_before rows ) ”
  &&  emp
).

Definition solver_return_wit_2 :=
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p < 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) > (n - k ))) (PreH10 : (0 <= p)) (PreH11 : (p <= n)) (PreH12 : (0 <= t)) (PreH13 : (t < (3 * n ))) (PreH14 : ((p > 0) -> ((t + ((2 * p ) - 1 ) ) < (3 * n )))) (PreH15 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH16 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH17 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 rows )
|--
  EX (out_spec: (@list (Z * Z)))  (out_after: (@list (@list Z))) ,
  “ (Spec cursor text out_spec ) ”
  &&  “ (SolverOutputBridge (3 * n ) out_spec t out_before out_after ) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 out_after )
) \/
(
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (n: Z) (k: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (p < 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1 ) > (n - k ))) (PreH10 : (0 <= p)) (PreH11 : (p <= n)) (PreH12 : (0 <= t)) (PreH13 : (t < (3 * n ))) (PreH14 : ((p > 0) -> ((t + ((2 * p ) - 1 ) ) < (3 * n )))) (PreH15 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH16 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH17 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))),
  TT && emp 
|--
  EX (out_spec: (@list (Z * Z))) ,
  “ (Spec cursor text out_spec ) ”
  &&  “ (SolverOutputBridge (3 * ((@Zlength Z) (text)) ) out_spec ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))) out_before rows ) ”
  &&  emp
).

Definition solver_partial_solve_wit_1 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) <= (n - k ))) (PreH9 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH10 : (1 < p)) (PreH11 : (p <= k)) (PreH12 : (0 <= t)) (PreH13 : (t < (3 * n ))) (PreH14 : (0 <= (t + 1 ))) (PreH15 : ((t + 1 ) < (3 * n ))) (PreH16 : (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH17 : (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p)))))) (PreH18 : (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows )) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH20 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (((@Zlength Z) ((Znth t rows inhabitant))) = 8) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (1 < p) ”
  &&  “ (p <= k) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (((t + (p - 1 ) ) + ((2 * n ) - 1 ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) ((LeftWalkPlan (k) (p))))) ”
  &&  “ (SolverOutputBridge (3 * n ) (LeftWalkPlan (k) (p)) t out_before rows ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows inhabitant))) = 8) ”
  &&  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
.

Definition solver_partial_solve_wit_2 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) <= (n - k ))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : (0 <= t)) (PreH12 : (t < (3 * n ))) (PreH13 : (0 <= (t + 1 ))) (PreH14 : ((t + 1 ) < (3 * n ))) (PreH15 : ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH16 : ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n ))) (PreH17 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH18 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH19 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH21 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= n) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n )))) ”
  &&  “ ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))))) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows inhabitant))) = 8) ”
  &&  (((s + ((p - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (p - 1 ) text 0))
  **  (CharArray.missing_i s (p - 1 ) 0 n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
.

Definition solver_partial_solve_wit_3 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) <= (n - k ))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : (0 <= t)) (PreH12 : (t < (3 * n ))) (PreH13 : (0 <= (t + 1 ))) (PreH14 : ((t + 1 ) < (3 * n ))) (PreH15 : ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH16 : ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n ))) (PreH17 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))))))) (PreH18 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH19 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH21 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (((@Zlength Z) ((Znth t rows inhabitant))) = 8) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= n) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ ((p < n) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n )))) ”
  &&  “ ((t + ((2 * (n - p ) ) + 1 ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))))) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p)))) t out_before rows ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows inhabitant))) = 8) ”
  &&  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
.

Definition solver_partial_solve_wit_4 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) <= (n - k ))) (PreH9 : (1 <= p)) (PreH10 : (p < n)) (PreH11 : (0 <= t)) (PreH12 : (t < (3 * n ))) (PreH13 : (0 <= (t + 1 ))) (PreH14 : ((t + 1 ) < (3 * n ))) (PreH15 : ((t + (2 * (n - p ) ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH17 : (Spec k text (LeftFirstPlan (k) (text)) )) (PreH18 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH20 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (((@Zlength Z) ((Znth t rows inhabitant))) = 8) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) <= (n - k )) ”
  &&  “ (1 <= p) ”
  &&  “ (p < n) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ ((t + (2 * (n - p ) ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z))))))))) ”
  &&  “ (Spec k text (LeftFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((LeftWalkPlan (k) (1))) ((ForwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows inhabitant))) = 8) ”
  &&  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
.

Definition solver_partial_solve_wit_5 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) > (n - k ))) (PreH9 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH10 : (k <= p)) (PreH11 : (p < n)) (PreH12 : (0 <= t)) (PreH13 : (t < (3 * n ))) (PreH14 : (0 <= (t + 1 ))) (PreH15 : ((t + 1 ) < (3 * n ))) (PreH16 : (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n ))) (PreH17 : (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p)))))) (PreH18 : (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows )) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH20 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (((@Zlength Z) ((Znth t rows inhabitant))) = 8) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (k <= p) ”
  &&  “ (p < n) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ (((t + (n - p ) ) + ((2 * n ) - 1 ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) ((RightWalkPlan (k) (p))))) ”
  &&  “ (SolverOutputBridge (3 * n ) (RightWalkPlan (k) (p)) t out_before rows ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows inhabitant))) = 8) ”
  &&  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
.

Definition solver_partial_solve_wit_6 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) > (n - k ))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : (0 <= t)) (PreH12 : (t < (3 * n ))) (PreH13 : (0 <= (t + 1 ))) (PreH14 : ((t + 1 ) < (3 * n ))) (PreH15 : ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH16 : ((t + ((2 * p ) - 1 ) ) < (3 * n ))) (PreH17 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH18 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH19 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH21 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= n) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n )))) ”
  &&  “ ((t + ((2 * p ) - 1 ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))))) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows inhabitant))) = 8) ”
  &&  (((s + ((p - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (p - 1 ) text 0))
  **  (CharArray.missing_i s (p - 1 ) 0 n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
.

Definition solver_partial_solve_wit_7 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) > (n - k ))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : (0 <= t)) (PreH12 : (t < (3 * n ))) (PreH13 : (0 <= (t + 1 ))) (PreH14 : ((t + 1 ) < (3 * n ))) (PreH15 : ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n ))))) (PreH16 : ((t + ((2 * p ) - 1 ) ) < (3 * n ))) (PreH17 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))))))) (PreH18 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH19 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH21 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (((@Zlength Z) ((Znth t rows inhabitant))) = 8) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= n) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ ((p > 1) -> ((0 <= (t + 2 )) /\ ((t + 2 ) < (3 * n )))) ”
  &&  “ ((t + ((2 * p ) - 1 ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))))) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p)))) t out_before rows ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows inhabitant))) = 8) ”
  &&  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
.

Definition solver_partial_solve_wit_8 :=
forall (cursor: Z) (text: (@list Z)) (out_before: (@list (@list Z))) (s: Z) (n: Z) (k: Z) (out: Z) (rows: (@list (@list Z))) (p: Z) (t: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1 ) > (n - k ))) (PreH9 : (1 < p)) (PreH10 : (p <= n)) (PreH11 : (0 <= t)) (PreH12 : (t < (3 * n ))) (PreH13 : (0 <= (t + 1 ))) (PreH14 : ((t + 1 ) < (3 * n ))) (PreH15 : ((t + (2 * (p - 1 ) ) ) < (3 * n ))) (PreH16 : (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))))))) (PreH17 : (Spec k text (RightFirstPlan (k) (text)) )) (PreH18 : (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows )) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8))) (PreH20 : (((@Zlength Z) ((Znth t rows inhabitant))) = 8)),
  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
  **  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
|--
  “ (((@Zlength Z) ((Znth t rows inhabitant))) = 8) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((((((65 <= (Znth j text 0)) /\ ((Znth j text 0) <= 90)) \/ ((48 <= (Znth j text 0)) /\ ((Znth j text 0) <= 57))) \/ ((Znth j text 0) = 46)) \/ ((Znth j text 0) = 33)) \/ ((Znth j text 0) = 44)) \/ ((Znth j text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ ((k - 1 ) > (n - k )) ”
  &&  “ (1 < p) ”
  &&  “ (p <= n) ”
  &&  “ (0 <= t) ”
  &&  “ (t < (3 * n )) ”
  &&  “ (0 <= (t + 1 )) ”
  &&  “ ((t + 1 ) < (3 * n )) ”
  &&  “ ((t + (2 * (p - 1 ) ) ) < (3 * n )) ”
  &&  “ (t = ((@Zlength (Z * Z)) (((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z))))))))) ”
  &&  “ (Spec k text (RightFirstPlan (k) (text)) ) ”
  &&  “ (SolverOutputBridge (3 * n ) ((@app (Z * Z)) (((@app (Z * Z)) ((RightWalkPlan (k) (n))) ((BackwardSweepPlan (text) (p))))) (((@cons (Z * Z)) ((PrintAction ((Znth (p - 1 ) text 0)))) ((@nil (Z * Z)))))) t out_before rows ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i rows inhabitant))) = 8)) ”
  &&  “ (((@Zlength Z) ((Znth t rows inhabitant))) = 8) ”
  &&  (CharArray.full ((out + (t * (8 * sizeof(CHAR)))) + (0 * sizeof(CHAR))) 8 (Znth t rows inhabitant) )
  **  (CharArray.full s n text )
  **  (CharArray2.missing_i out t 0 (3 * n ) 8 rows )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.
Include array2_char_Strategy_Correct.
Include array2_ext_Strategy_Correct.

Axiom proof_of_write_left_safety_wit_1 : write_left_safety_wit_1.
Axiom proof_of_write_left_safety_wit_2 : write_left_safety_wit_2.
Axiom proof_of_write_left_safety_wit_3 : write_left_safety_wit_3.
Axiom proof_of_write_left_safety_wit_4 : write_left_safety_wit_4.
Axiom proof_of_write_left_safety_wit_5 : write_left_safety_wit_5.
Axiom proof_of_write_left_safety_wit_6 : write_left_safety_wit_6.
Axiom proof_of_write_left_safety_wit_7 : write_left_safety_wit_7.
Axiom proof_of_write_left_safety_wit_8 : write_left_safety_wit_8.
Axiom proof_of_write_left_safety_wit_9 : write_left_safety_wit_9.
Axiom proof_of_write_left_safety_wit_10 : write_left_safety_wit_10.
Axiom proof_of_write_left_return_wit_1 : write_left_return_wit_1.
Axiom proof_of_write_left_partial_solve_wit_1 : write_left_partial_solve_wit_1.
Axiom proof_of_write_left_partial_solve_wit_2 : write_left_partial_solve_wit_2.
Axiom proof_of_write_left_partial_solve_wit_3 : write_left_partial_solve_wit_3.
Axiom proof_of_write_left_partial_solve_wit_4 : write_left_partial_solve_wit_4.
Axiom proof_of_write_left_partial_solve_wit_5 : write_left_partial_solve_wit_5.
Axiom proof_of_write_right_safety_wit_1 : write_right_safety_wit_1.
Axiom proof_of_write_right_safety_wit_2 : write_right_safety_wit_2.
Axiom proof_of_write_right_safety_wit_3 : write_right_safety_wit_3.
Axiom proof_of_write_right_safety_wit_4 : write_right_safety_wit_4.
Axiom proof_of_write_right_safety_wit_5 : write_right_safety_wit_5.
Axiom proof_of_write_right_safety_wit_6 : write_right_safety_wit_6.
Axiom proof_of_write_right_safety_wit_7 : write_right_safety_wit_7.
Axiom proof_of_write_right_safety_wit_8 : write_right_safety_wit_8.
Axiom proof_of_write_right_safety_wit_9 : write_right_safety_wit_9.
Axiom proof_of_write_right_safety_wit_10 : write_right_safety_wit_10.
Axiom proof_of_write_right_safety_wit_11 : write_right_safety_wit_11.
Axiom proof_of_write_right_safety_wit_12 : write_right_safety_wit_12.
Axiom proof_of_write_right_return_wit_1 : write_right_return_wit_1.
Axiom proof_of_write_right_partial_solve_wit_1 : write_right_partial_solve_wit_1.
Axiom proof_of_write_right_partial_solve_wit_2 : write_right_partial_solve_wit_2.
Axiom proof_of_write_right_partial_solve_wit_3 : write_right_partial_solve_wit_3.
Axiom proof_of_write_right_partial_solve_wit_4 : write_right_partial_solve_wit_4.
Axiom proof_of_write_right_partial_solve_wit_5 : write_right_partial_solve_wit_5.
Axiom proof_of_write_right_partial_solve_wit_6 : write_right_partial_solve_wit_6.
Axiom proof_of_write_print_safety_wit_1 : write_print_safety_wit_1.
Axiom proof_of_write_print_safety_wit_2 : write_print_safety_wit_2.
Axiom proof_of_write_print_safety_wit_3 : write_print_safety_wit_3.
Axiom proof_of_write_print_safety_wit_4 : write_print_safety_wit_4.
Axiom proof_of_write_print_safety_wit_5 : write_print_safety_wit_5.
Axiom proof_of_write_print_safety_wit_6 : write_print_safety_wit_6.
Axiom proof_of_write_print_safety_wit_7 : write_print_safety_wit_7.
Axiom proof_of_write_print_safety_wit_8 : write_print_safety_wit_8.
Axiom proof_of_write_print_safety_wit_9 : write_print_safety_wit_9.
Axiom proof_of_write_print_safety_wit_10 : write_print_safety_wit_10.
Axiom proof_of_write_print_safety_wit_11 : write_print_safety_wit_11.
Axiom proof_of_write_print_safety_wit_12 : write_print_safety_wit_12.
Axiom proof_of_write_print_safety_wit_13 : write_print_safety_wit_13.
Axiom proof_of_write_print_safety_wit_14 : write_print_safety_wit_14.
Axiom proof_of_write_print_safety_wit_15 : write_print_safety_wit_15.
Axiom proof_of_write_print_return_wit_1 : write_print_return_wit_1.
Axiom proof_of_write_print_partial_solve_wit_1 : write_print_partial_solve_wit_1.
Axiom proof_of_write_print_partial_solve_wit_2 : write_print_partial_solve_wit_2.
Axiom proof_of_write_print_partial_solve_wit_3 : write_print_partial_solve_wit_3.
Axiom proof_of_write_print_partial_solve_wit_4 : write_print_partial_solve_wit_4.
Axiom proof_of_write_print_partial_solve_wit_5 : write_print_partial_solve_wit_5.
Axiom proof_of_write_print_partial_solve_wit_6 : write_print_partial_solve_wit_6.
Axiom proof_of_write_print_partial_solve_wit_7 : write_print_partial_solve_wit_7.
Axiom proof_of_write_print_partial_solve_wit_8 : write_print_partial_solve_wit_8.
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
Axiom proof_of_solver_safety_wit_21 : solver_safety_wit_21.
Axiom proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Axiom proof_of_solver_safety_wit_23 : solver_safety_wit_23.
Axiom proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Axiom proof_of_solver_safety_wit_25 : solver_safety_wit_25.
Axiom proof_of_solver_safety_wit_26 : solver_safety_wit_26.
Axiom proof_of_solver_safety_wit_27 : solver_safety_wit_27.
Axiom proof_of_solver_safety_wit_28 : solver_safety_wit_28.
Axiom proof_of_solver_safety_wit_29 : solver_safety_wit_29.
Axiom proof_of_solver_safety_wit_30 : solver_safety_wit_30.
Axiom proof_of_solver_safety_wit_31 : solver_safety_wit_31.
Axiom proof_of_solver_safety_wit_32 : solver_safety_wit_32.
Axiom proof_of_solver_safety_wit_33 : solver_safety_wit_33.
Axiom proof_of_solver_safety_wit_34 : solver_safety_wit_34.
Axiom proof_of_solver_safety_wit_35 : solver_safety_wit_35.
Axiom proof_of_solver_safety_wit_36 : solver_safety_wit_36.
Axiom proof_of_solver_safety_wit_37 : solver_safety_wit_37.
Axiom proof_of_solver_safety_wit_38 : solver_safety_wit_38.
Axiom proof_of_solver_safety_wit_39 : solver_safety_wit_39.
Axiom proof_of_solver_safety_wit_40 : solver_safety_wit_40.
Axiom proof_of_solver_safety_wit_41 : solver_safety_wit_41.
Axiom proof_of_solver_safety_wit_42 : solver_safety_wit_42.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Axiom proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Axiom proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Axiom proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.

End VC_Correct.
