From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2024.P11361 Require Import edit_c_program.
From SimpleC.Verification.BuiltIn Require Import common_strategy_goal.
From SimpleC.Verification.BuiltIn Require Import common_strategy_proof.
From SimpleC.Verification.BuiltIn Require Import char_array_strategy_goal.
From SimpleC.Verification.BuiltIn Require Import char_array_strategy_proof.
From SimpleC.Verification.BuiltIn Require Import int_array_strategy_goal.
From SimpleC.Verification.BuiltIn Require Import int_array_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2024.P11361 Require Import edit_c_program_spec.
Import edit_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2024.P11361.edit_lib.
Local Open Scope sac_scope.

(*----- Function read_block -----*)

Definition read_block_safety_wit_1 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < n)) (PreH5 : (((@Zlength Z) (s0)) = n)) (PreH6 : (((@Zlength Z) (t0)) = n)) (PreH7 : (((@Zlength Z) (oldc)) = 2)) (PreH8 : (edit_binary_pair s0 t0 n )) (PreH9 : (edit_boundary t0 start )),
  ((( &( "last" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ ((start + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition read_block_safety_wit_2 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < n)) (PreH5 : (((@Zlength Z) (s0)) = n)) (PreH6 : (((@Zlength Z) (t0)) = n)) (PreH7 : (((@Zlength Z) (oldc)) = 2)) (PreH8 : (edit_binary_pair s0 t0 n )) (PreH9 : (edit_boundary t0 start )),
  ((( &( "last" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition read_block_safety_wit_3 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < n)) (PreH5 : (((@Zlength Z) (s0)) = n)) (PreH6 : (((@Zlength Z) (t0)) = n)) (PreH7 : (((@Zlength Z) (oldc)) = 2)) (PreH8 : (edit_binary_pair s0 t0 n )) (PreH9 : (edit_boundary t0 start )),
  (CharArray.full movable n t0 )
  **  ((( &( "last" ) )) # Int  |-> (start + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  (CharArray.full s n s0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ (49 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 49) ”
.

Definition read_block_safety_wit_4 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : (last < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (CharArray.full movable n t0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharArray.full s n s0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ (49 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 49) ”
.

Definition read_block_safety_wit_5 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : ((Znth last t0 0) = 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (CharArray.full movable n t0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharArray.full s n s0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ ((last + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (last + 1 )) ”
.

Definition read_block_safety_wit_6 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : ((Znth last t0 0) = 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (CharArray.full movable n t0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharArray.full s n s0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition read_block_safety_wit_7 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition read_block_safety_wit_8 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (CharArray.full movable n t0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharArray.full s n s0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition read_block_safety_wit_9 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  (CharArray.full movable n t0 )
  **  ((( &( "last" ) )) # Int  |-> (start + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  (CharArray.full s n s0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition read_block_safety_wit_10 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition read_block_safety_wit_11 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (CharArray.full movable n t0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharArray.full s n s0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition read_block_safety_wit_12 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  (CharArray.full movable n t0 )
  **  ((( &( "last" ) )) # Int  |-> (start + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  (CharArray.full s n s0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition read_block_safety_wit_13 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (IntArray.full remaining 2 ((@replace_Znth Z) (0) (0) (oldc)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition read_block_safety_wit_14 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (IntArray.full remaining 2 ((@replace_Znth Z) (0) (0) (oldc)) )
  **  (CharArray.full movable n t0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharArray.full s n s0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition read_block_safety_wit_15 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  (IntArray.full remaining 2 ((@replace_Znth Z) (0) (0) (oldc)) )
  **  (CharArray.full movable n t0 )
  **  ((( &( "last" ) )) # Int  |-> (start + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  (CharArray.full s n s0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition read_block_safety_wit_16 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (IntArray.full remaining 2 ((@replace_Znth Z) (0) (0) (oldc)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition read_block_safety_wit_17 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (IntArray.full remaining 2 ((@replace_Znth Z) (0) (0) (oldc)) )
  **  (CharArray.full movable n t0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharArray.full s n s0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition read_block_safety_wit_18 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  (IntArray.full remaining 2 ((@replace_Znth Z) (0) (0) (oldc)) )
  **  (CharArray.full movable n t0 )
  **  ((( &( "last" ) )) # Int  |-> (start + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  (CharArray.full s n s0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition read_block_safety_wit_19 :=
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (CharArray.full s n s0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c )
  **  ((block_end) # Int  |-> olde)
|--
  “ (((Znth i s0 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i s0 0) - 48 )) ”
.

Definition read_block_safety_wit_20 :=
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (CharArray.full s n s0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c )
  **  ((block_end) # Int  |-> olde)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition read_block_safety_wit_21 :=
(
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (IntArray.full remaining 2 c )
  **  (CharArray.full s n s0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) ”
) \/
(
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (IntArray.full remaining 2 c )
  **  (CharArray.full s n s0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) ”
).

Definition read_block_safety_wit_21_split_goal_1 :=
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (IntArray.full remaining 2 c )
  **  (CharArray.full s n s0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 ) <= INT_MAX) ”
.

Definition read_block_safety_wit_21_split_goal_2 :=
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (IntArray.full remaining 2 c )
  **  (CharArray.full s n s0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ ((INT_MIN) <= ((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) ”
.

Definition read_block_safety_wit_22 :=
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (CharArray.full s n s0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c )
  **  ((block_end) # Int  |-> olde)
|--
  “ (((Znth i s0 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i s0 0) - 48 )) ”
.

Definition read_block_safety_wit_23 :=
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (CharArray.full s n s0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c )
  **  ((block_end) # Int  |-> olde)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition read_block_safety_wit_24 :=
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (IntArray.full remaining 2 c )
  **  (CharArray.full s n s0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition read_block_safety_wit_25 :=
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (IntArray.full remaining 2 ((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c)) )
  **  (CharArray.full s n s0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition read_block_safety_wit_26 :=
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (IntArray.full remaining 2 ((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c)) )
  **  (CharArray.full s n s0 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "movable" ) )) # Ptr  |-> movable)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "remaining" ) )) # Ptr  |-> remaining)
  **  ((( &( "block_end" ) )) # Ptr  |-> block_end)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition read_block_entail_wit_1 :=
(
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z)  (PreH1 : ((Znth start t0 0) = 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  (CharArray.full movable n t0 )
  **  (CharArray.full s n s0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < (start + 1 )) ”
  &&  “ ((start + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (oldc)) = 2) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_boundary t0 start ) ”
  &&  “ forall (j : Z), (((start <= j) /\ (j < (start + 1 ))) -> (((@Znth Z) (j) (t0) (0)) = 49)) ”
  &&  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
) \/
(
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z)  (PreH1 : ((Znth start t0 0) = 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  TT && emp 
|--
  “ forall (j : Z), (((start <= j) /\ (j < (start + 1 ))) -> (((@Znth Z) (j) (t0) (0)) = 49)) ”
  &&  emp
).

Definition read_block_entail_wit_1_split_goal_1 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z)  (PreH1 : ((Znth start t0 0) = 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  forall (j : Z), (((start <= j) /\ (j < (start + 1 ))) -> (((@Znth Z) (j) (t0) (0)) = 49))
.

Definition read_block_entail_wit_2 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : ((Znth last t0 0) = 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (CharArray.full movable n t0 )
  **  (CharArray.full s n s0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < (last + 1 )) ”
  &&  “ ((last + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (oldc)) = 2) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_boundary t0 start ) ”
  &&  “ forall (j : Z), (((start <= j) /\ (j < (last + 1 ))) -> (((@Znth Z) (j) (t0) (0)) = 49)) ”
  &&  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
.

Definition read_block_entail_wit_3_1 :=
(
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (IntArray.full remaining 2 ((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc)))) )
  **  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
|--
  EX (c: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < last) ”
  &&  “ (last <= n) ”
  &&  “ (start <= start) ”
  &&  “ (start <= last) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (c)) = 2) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_block t0 start last ) ”
  &&  “ (edit_boundary t0 last ) ”
  &&  “ (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (48))) ”
  &&  “ (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (49))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c) (0))) ”
  &&  “ ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (start - start )) ”
  &&  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c )
  **  ((block_end) # Int  |-> olde)
) \/
(
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  TT && emp 
|--
  “ ((((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) + ((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) ) = (start - start )) ”
  &&  “ (0 <= ((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0))) ”
  &&  “ (((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (49))) ”
  &&  “ (((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (48))) ”
  &&  “ (edit_boundary t0 last ) ”
  &&  “ (edit_block t0 start last ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc)))))) = 2) ”
  &&  emp
).

Definition read_block_entail_wit_3_1_split_goal_1 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  ((((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) + ((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) ) = (start - start ))
.

Definition read_block_entail_wit_3_1_split_goal_2 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (0 <= ((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)))
.

Definition read_block_entail_wit_3_1_split_goal_3 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (0 <= ((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)))
.

Definition read_block_entail_wit_3_1_split_goal_4 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (49)))
.

Definition read_block_entail_wit_3_1_split_goal_5 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (48)))
.

Definition read_block_entail_wit_3_1_split_goal_6 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (edit_boundary t0 last )
.

Definition read_block_entail_wit_3_1_split_goal_7 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (edit_block t0 start last )
.

Definition read_block_entail_wit_3_1_split_goal_8 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (((@Zlength Z) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc)))))) = 2)
.

Definition read_block_entail_wit_3_2 :=
(
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (IntArray.full remaining 2 ((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc)))) )
  **  (CharArray.full movable n t0 )
  **  (CharArray.full s n s0 )
  **  ((block_end) # Int  |-> olde)
|--
  EX (c: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < last) ”
  &&  “ (last <= n) ”
  &&  “ (start <= start) ”
  &&  “ (start <= last) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (c)) = 2) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_block t0 start last ) ”
  &&  “ (edit_boundary t0 last ) ”
  &&  “ (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (48))) ”
  &&  “ (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (49))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c) (0))) ”
  &&  “ ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (start - start )) ”
  &&  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c )
  **  ((block_end) # Int  |-> olde)
) \/
(
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  TT && emp 
|--
  “ ((((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) + ((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) ) = (start - start )) ”
  &&  “ (0 <= ((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0))) ”
  &&  “ (((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (49))) ”
  &&  “ (((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (48))) ”
  &&  “ (edit_boundary t0 last ) ”
  &&  “ (edit_block t0 start last ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc)))))) = 2) ”
  &&  emp
).

Definition read_block_entail_wit_3_2_split_goal_1 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  ((((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) + ((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) ) = (start - start ))
.

Definition read_block_entail_wit_3_2_split_goal_2 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (0 <= ((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)))
.

Definition read_block_entail_wit_3_2_split_goal_3 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (0 <= ((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)))
.

Definition read_block_entail_wit_3_2_split_goal_4 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (49)))
.

Definition read_block_entail_wit_3_2_split_goal_5 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (48)))
.

Definition read_block_entail_wit_3_2_split_goal_6 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (edit_boundary t0 last )
.

Definition read_block_entail_wit_3_2_split_goal_7 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (edit_block t0 start last )
.

Definition read_block_entail_wit_3_2_split_goal_8 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (((@Zlength Z) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc)))))) = 2)
.

Definition read_block_entail_wit_3_3 :=
(
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  (IntArray.full remaining 2 ((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc)))) )
  **  (CharArray.full movable n t0 )
  **  (CharArray.full s n s0 )
  **  ((block_end) # Int  |-> olde)
|--
  EX (c: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < (start + 1 )) ”
  &&  “ ((start + 1 ) <= n) ”
  &&  “ (start <= start) ”
  &&  “ (start <= (start + 1 )) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (c)) = 2) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_block t0 start (start + 1 ) ) ”
  &&  “ (edit_boundary t0 (start + 1 ) ) ”
  &&  “ (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (48))) ”
  &&  “ (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (49))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c) (0))) ”
  &&  “ ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (start - start )) ”
  &&  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c )
  **  ((block_end) # Int  |-> olde)
) \/
(
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  TT && emp 
|--
  “ ((((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) + ((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) ) = (start - start )) ”
  &&  “ (0 <= ((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0))) ”
  &&  “ (((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (49))) ”
  &&  “ (((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (48))) ”
  &&  “ (edit_boundary t0 (start + 1 ) ) ”
  &&  “ (edit_block t0 start (start + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc)))))) = 2) ”
  &&  emp
).

Definition read_block_entail_wit_3_3_split_goal_1 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  ((((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) + ((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) ) = (start - start ))
.

Definition read_block_entail_wit_3_3_split_goal_2 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  (0 <= ((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)))
.

Definition read_block_entail_wit_3_3_split_goal_3 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  (0 <= ((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)))
.

Definition read_block_entail_wit_3_3_split_goal_4 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  (((@Znth Z) (1) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (49)))
.

Definition read_block_entail_wit_3_3_split_goal_5 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  (((@Znth Z) (0) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc))))) (0)) = (edit_count (((@sublist Z) (start) (start) (s0))) (48)))
.

Definition read_block_entail_wit_3_3_split_goal_6 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  (edit_boundary t0 (start + 1 ) )
.

Definition read_block_entail_wit_3_3_split_goal_7 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  (edit_block t0 start (start + 1 ) )
.

Definition read_block_entail_wit_3_3_split_goal_8 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (n: Z) (start: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  (((@Zlength Z) (((@replace_Znth Z) (1) (0) (((@replace_Znth Z) (0) (0) (oldc)))))) = 2)
.

Definition read_block_entail_wit_4 :=
(
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (i < last)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (start <= i)) (PreH8 : (i <= last)) (PreH9 : (((@Zlength Z) (s0)) = n)) (PreH10 : (((@Zlength Z) (t0)) = n)) (PreH11 : (((@Zlength Z) (c)) = 2)) (PreH12 : (edit_binary_pair s0 t0 n )) (PreH13 : (edit_block t0 start last )) (PreH14 : (edit_boundary t0 last )) (PreH15 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH16 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH17 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH18 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH19 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c )
  **  ((block_end) # Int  |-> olde)
|--
  EX (c_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < last) ”
  &&  “ (last <= n) ”
  &&  “ (start <= i) ”
  &&  “ (i < last) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (c_2)) = 2) ”
  &&  “ (48 <= ((@Znth Z) (i) (s0) (0))) ”
  &&  “ (((@Znth Z) (i) (s0) (0)) <= 49) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_block t0 start last ) ”
  &&  “ (edit_boundary t0 last ) ”
  &&  “ (((@Znth Z) (0) (c_2) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48))) ”
  &&  “ (((@Znth Z) (1) (c_2) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c_2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c_2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c_2) (0)) + ((@Znth Z) (1) (c_2) (0)) ) = (i - start )) ”
  &&  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c_2 )
  **  ((block_end) # Int  |-> olde)
) \/
(
forall (s0: (@list Z)) (t0: (@list Z)) (n: Z) (start: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (i < last)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (start <= i)) (PreH8 : (i <= last)) (PreH9 : (((@Zlength Z) (s0)) = n)) (PreH10 : (((@Zlength Z) (t0)) = n)) (PreH11 : (((@Zlength Z) (c)) = 2)) (PreH12 : (edit_binary_pair s0 t0 n )) (PreH13 : (edit_block t0 start last )) (PreH14 : (edit_boundary t0 last )) (PreH15 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH16 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH17 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH18 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH19 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  TT && emp 
|--
  “ (((@Znth Z) (i) (s0) (0)) <= 49) ”
  &&  “ (48 <= ((@Znth Z) (i) (s0) (0))) ”
  &&  emp
).

Definition read_block_entail_wit_4_split_goal_1 :=
forall (s0: (@list Z)) (t0: (@list Z)) (n: Z) (start: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (i < last)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (start <= i)) (PreH8 : (i <= last)) (PreH9 : (((@Zlength Z) (s0)) = n)) (PreH10 : (((@Zlength Z) (t0)) = n)) (PreH11 : (((@Zlength Z) (c)) = 2)) (PreH12 : (edit_binary_pair s0 t0 n )) (PreH13 : (edit_block t0 start last )) (PreH14 : (edit_boundary t0 last )) (PreH15 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH16 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH17 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH18 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH19 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (((@Znth Z) (i) (s0) (0)) <= 49)
.

Definition read_block_entail_wit_4_split_goal_2 :=
forall (s0: (@list Z)) (t0: (@list Z)) (n: Z) (start: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (i < last)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (start <= i)) (PreH8 : (i <= last)) (PreH9 : (((@Zlength Z) (s0)) = n)) (PreH10 : (((@Zlength Z) (t0)) = n)) (PreH11 : (((@Zlength Z) (c)) = 2)) (PreH12 : (edit_binary_pair s0 t0 n )) (PreH13 : (edit_block t0 start last )) (PreH14 : (edit_boundary t0 last )) (PreH15 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH16 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH17 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH18 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH19 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (48 <= ((@Znth Z) (i) (s0) (0)))
.

Definition read_block_entail_wit_5 :=
(
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (IntArray.full remaining 2 ((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c)) )
  **  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
|--
  EX (c_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < last) ”
  &&  “ (last <= n) ”
  &&  “ (start <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= last) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (c_2)) = 2) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_block t0 start last ) ”
  &&  “ (edit_boundary t0 last ) ”
  &&  “ (((@Znth Z) (0) (c_2) (0)) = (edit_count (((@sublist Z) (start) ((i + 1 )) (s0))) (48))) ”
  &&  “ (((@Znth Z) (1) (c_2) (0)) = (edit_count (((@sublist Z) (start) ((i + 1 )) (s0))) (49))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c_2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c_2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c_2) (0)) + ((@Znth Z) (1) (c_2) (0)) ) = ((i + 1 ) - start )) ”
  &&  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c_2 )
  **  ((block_end) # Int  |-> olde)
) \/
(
forall (s0: (@list Z)) (t0: (@list Z)) (n: Z) (start: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  TT && emp 
|--
  “ ((((@Znth Z) (0) (((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c))) (0)) + ((@Znth Z) (1) (((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c))) (0)) ) = ((i + 1 ) - start )) ”
  &&  “ (0 <= ((@Znth Z) (1) (((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c))) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c))) (0))) ”
  &&  “ (((@Znth Z) (1) (((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c))) (0)) = (edit_count (((@sublist Z) (start) ((i + 1 )) (s0))) (49))) ”
  &&  “ (((@Znth Z) (0) (((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c))) (0)) = (edit_count (((@sublist Z) (start) ((i + 1 )) (s0))) (48))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c)))) = 2) ”
  &&  emp
).

Definition read_block_entail_wit_5_split_goal_1 :=
forall (s0: (@list Z)) (t0: (@list Z)) (n: Z) (start: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  ((((@Znth Z) (0) (((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c))) (0)) + ((@Znth Z) (1) (((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c))) (0)) ) = ((i + 1 ) - start ))
.

Definition read_block_entail_wit_5_split_goal_2 :=
forall (s0: (@list Z)) (t0: (@list Z)) (n: Z) (start: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (0 <= ((@Znth Z) (1) (((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c))) (0)))
.

Definition read_block_entail_wit_5_split_goal_3 :=
forall (s0: (@list Z)) (t0: (@list Z)) (n: Z) (start: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (0 <= ((@Znth Z) (0) (((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c))) (0)))
.

Definition read_block_entail_wit_5_split_goal_4 :=
forall (s0: (@list Z)) (t0: (@list Z)) (n: Z) (start: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (((@Znth Z) (1) (((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c))) (0)) = (edit_count (((@sublist Z) (start) ((i + 1 )) (s0))) (49)))
.

Definition read_block_entail_wit_5_split_goal_5 :=
forall (s0: (@list Z)) (t0: (@list Z)) (n: Z) (start: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (((@Znth Z) (0) (((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c))) (0)) = (edit_count (((@sublist Z) (start) ((i + 1 )) (s0))) (48)))
.

Definition read_block_entail_wit_5_split_goal_6 :=
forall (s0: (@list Z)) (t0: (@list Z)) (n: Z) (start: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth i s0 0) - 48 )) (((Znth ((Znth i s0 0) - 48 ) c 0) + 1 )) (c)))) = 2)
.

Definition read_block_return_wit_1 :=
(
forall (s0: (@list Z)) (t0: (@list Z)) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (i >= last)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (start <= i)) (PreH8 : (i <= last)) (PreH9 : (((@Zlength Z) (s0)) = n)) (PreH10 : (((@Zlength Z) (t0)) = n)) (PreH11 : (((@Zlength Z) (c)) = 2)) (PreH12 : (edit_binary_pair s0 t0 n )) (PreH13 : (edit_block t0 start last )) (PreH14 : (edit_boundary t0 last )) (PreH15 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH16 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH17 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH18 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH19 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c )
  **  ((block_end) # Int  |-> last)
|--
  EX (e: Z)  (c_2: (@list Z)) ,
  “ (start < e) ”
  &&  “ (e <= n) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (c_2)) = 2) ”
  &&  “ (edit_block t0 start e ) ”
  &&  “ (((@Znth Z) (0) (c_2) (0)) = (edit_count (((@sublist Z) (start) (e) (s0))) (48))) ”
  &&  “ (((@Znth Z) (1) (c_2) (0)) = (edit_count (((@sublist Z) (start) (e) (s0))) (49))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c_2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c_2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c_2) (0)) + ((@Znth Z) (1) (c_2) (0)) ) = (e - start )) ”
  &&  “ (edit_boundary t0 e ) ”
  &&  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c_2 )
  **  ((block_end) # Int  |-> e)
) \/
(
forall (s0: (@list Z)) (t0: (@list Z)) (n: Z) (start: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (i >= last)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (start <= i)) (PreH8 : (i <= last)) (PreH9 : (((@Zlength Z) (s0)) = n)) (PreH10 : (((@Zlength Z) (t0)) = n)) (PreH11 : (((@Zlength Z) (c)) = 2)) (PreH12 : (edit_binary_pair s0 t0 n )) (PreH13 : (edit_block t0 start last )) (PreH14 : (edit_boundary t0 last )) (PreH15 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH16 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH17 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH18 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH19 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  TT && emp 
|--
  “ (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (last) (s0))) (49))) ”
  &&  “ (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (last) (s0))) (48))) ”
  &&  emp
).

Definition read_block_return_wit_1_split_goal_1 :=
forall (s0: (@list Z)) (t0: (@list Z)) (n: Z) (start: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (i >= last)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (start <= i)) (PreH8 : (i <= last)) (PreH9 : (((@Zlength Z) (s0)) = n)) (PreH10 : (((@Zlength Z) (t0)) = n)) (PreH11 : (((@Zlength Z) (c)) = 2)) (PreH12 : (edit_binary_pair s0 t0 n )) (PreH13 : (edit_block t0 start last )) (PreH14 : (edit_boundary t0 last )) (PreH15 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH16 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH17 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH18 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH19 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (last) (s0))) (49)))
.

Definition read_block_return_wit_1_split_goal_2 :=
forall (s0: (@list Z)) (t0: (@list Z)) (n: Z) (start: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (i >= last)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (start <= i)) (PreH8 : (i <= last)) (PreH9 : (((@Zlength Z) (s0)) = n)) (PreH10 : (((@Zlength Z) (t0)) = n)) (PreH11 : (((@Zlength Z) (c)) = 2)) (PreH12 : (edit_binary_pair s0 t0 n )) (PreH13 : (edit_block t0 start last )) (PreH14 : (edit_boundary t0 last )) (PreH15 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH16 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH17 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH18 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH19 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (last) (s0))) (48)))
.

Definition read_block_partial_solve_wit_1 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < n)) (PreH5 : (((@Zlength Z) (s0)) = n)) (PreH6 : (((@Zlength Z) (t0)) = n)) (PreH7 : (((@Zlength Z) (oldc)) = 2)) (PreH8 : (edit_binary_pair s0 t0 n )) (PreH9 : (edit_boundary t0 start )),
  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < n) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (oldc)) = 2) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_boundary t0 start ) ”
  &&  (((movable + (start * sizeof(CHAR)))) # Char  |-> (Znth start t0 0))
  **  (CharArray.missing_i movable start 0 n t0 )
  **  (CharArray.full s n s0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
.

Definition read_block_partial_solve_wit_2 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : (last < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ (last < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < last) ”
  &&  “ (last <= n) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (oldc)) = 2) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_boundary t0 start ) ”
  &&  “ forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49)) ”
  &&  (((movable + (last * sizeof(CHAR)))) # Char  |-> (Znth last t0 0))
  **  (CharArray.missing_i movable last 0 n t0 )
  **  (CharArray.full s n s0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
.

Definition read_block_partial_solve_wit_3 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ (last >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < last) ”
  &&  “ (last <= n) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (oldc)) = 2) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_boundary t0 start ) ”
  &&  “ forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49)) ”
  &&  (((remaining + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i remaining 0 0 2 oldc )
  **  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
.

Definition read_block_partial_solve_wit_4 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (CharArray.full movable n t0 )
  **  (CharArray.full s n s0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ ((Znth last t0 0) <> 49) ”
  &&  “ (last < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < last) ”
  &&  “ (last <= n) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (oldc)) = 2) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_boundary t0 start ) ”
  &&  “ forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49)) ”
  &&  (((remaining + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i remaining 0 0 2 oldc )
  **  (CharArray.full movable n t0 )
  **  (CharArray.full s n s0 )
  **  ((block_end) # Int  |-> olde)
.

Definition read_block_partial_solve_wit_5 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  (CharArray.full movable n t0 )
  **  (CharArray.full s n s0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)
|--
  “ ((Znth start t0 0) <> 49) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < n) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (oldc)) = 2) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_boundary t0 start ) ”
  &&  (((remaining + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i remaining 0 0 2 oldc )
  **  (CharArray.full movable n t0 )
  **  (CharArray.full s n s0 )
  **  ((block_end) # Int  |-> olde)
.

Definition read_block_partial_solve_wit_6 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : (last >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < last)) (PreH6 : (last <= n)) (PreH7 : (((@Zlength Z) (s0)) = n)) (PreH8 : (((@Zlength Z) (t0)) = n)) (PreH9 : (((@Zlength Z) (oldc)) = 2)) (PreH10 : (edit_binary_pair s0 t0 n )) (PreH11 : (edit_boundary t0 start )) (PreH12 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (IntArray.full remaining 2 ((@replace_Znth Z) (0) (0) (oldc)) )
  **  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ (last >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < last) ”
  &&  “ (last <= n) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (oldc)) = 2) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_boundary t0 start ) ”
  &&  “ forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49)) ”
  &&  (((remaining + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i remaining 1 0 2 ((@replace_Znth Z) (0) (0) (oldc)) )
  **  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
.

Definition read_block_partial_solve_wit_7 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (last: Z)  (PreH1 : ((Znth last t0 0) <> 49)) (PreH2 : (last < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= start)) (PreH6 : (start < last)) (PreH7 : (last <= n)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (oldc)) = 2)) (PreH11 : (edit_binary_pair s0 t0 n )) (PreH12 : (edit_boundary t0 start )) (PreH13 : forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49))),
  (IntArray.full remaining 2 ((@replace_Znth Z) (0) (0) (oldc)) )
  **  (CharArray.full movable n t0 )
  **  (CharArray.full s n s0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ ((Znth last t0 0) <> 49) ”
  &&  “ (last < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < last) ”
  &&  “ (last <= n) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (oldc)) = 2) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_boundary t0 start ) ”
  &&  “ forall (j : Z), (((start <= j) /\ (j < last)) -> (((@Znth Z) (j) (t0) (0)) = 49)) ”
  &&  (((remaining + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i remaining 1 0 2 ((@replace_Znth Z) (0) (0) (oldc)) )
  **  (CharArray.full movable n t0 )
  **  (CharArray.full s n s0 )
  **  ((block_end) # Int  |-> olde)
.

Definition read_block_partial_solve_wit_8 :=
forall (s0: (@list Z)) (t0: (@list Z)) (oldc: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z)  (PreH1 : ((Znth start t0 0) <> 49)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (((@Zlength Z) (s0)) = n)) (PreH7 : (((@Zlength Z) (t0)) = n)) (PreH8 : (((@Zlength Z) (oldc)) = 2)) (PreH9 : (edit_binary_pair s0 t0 n )) (PreH10 : (edit_boundary t0 start )),
  (IntArray.full remaining 2 ((@replace_Znth Z) (0) (0) (oldc)) )
  **  (CharArray.full movable n t0 )
  **  (CharArray.full s n s0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ ((Znth start t0 0) <> 49) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < n) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (oldc)) = 2) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_boundary t0 start ) ”
  &&  (((remaining + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i remaining 1 0 2 ((@replace_Znth Z) (0) (0) (oldc)) )
  **  (CharArray.full movable n t0 )
  **  (CharArray.full s n s0 )
  **  ((block_end) # Int  |-> olde)
.

Definition read_block_partial_solve_wit_9 :=
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c )
  **  ((block_end) # Int  |-> olde)
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < last) ”
  &&  “ (last <= n) ”
  &&  “ (start <= i) ”
  &&  “ (i < last) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (c)) = 2) ”
  &&  “ (48 <= ((@Znth Z) (i) (s0) (0))) ”
  &&  “ (((@Znth Z) (i) (s0) (0)) <= 49) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_block t0 start last ) ”
  &&  “ (edit_boundary t0 last ) ”
  &&  “ (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48))) ”
  &&  “ (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c) (0))) ”
  &&  “ ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start )) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i s0 0))
  **  (CharArray.missing_i s i 0 n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c )
  **  ((block_end) # Int  |-> olde)
.

Definition read_block_partial_solve_wit_10 :=
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c )
  **  ((block_end) # Int  |-> olde)
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < last) ”
  &&  “ (last <= n) ”
  &&  “ (start <= i) ”
  &&  “ (i < last) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (c)) = 2) ”
  &&  “ (48 <= ((@Znth Z) (i) (s0) (0))) ”
  &&  “ (((@Znth Z) (i) (s0) (0)) <= 49) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_block t0 start last ) ”
  &&  “ (edit_boundary t0 last ) ”
  &&  “ (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48))) ”
  &&  “ (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c) (0))) ”
  &&  “ ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start )) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i s0 0))
  **  (CharArray.missing_i s i 0 n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c )
  **  ((block_end) # Int  |-> olde)
.

Definition read_block_partial_solve_wit_11 :=
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c )
  **  ((block_end) # Int  |-> olde)
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < last) ”
  &&  “ (last <= n) ”
  &&  “ (start <= i) ”
  &&  “ (i < last) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (c)) = 2) ”
  &&  “ (48 <= ((@Znth Z) (i) (s0) (0))) ”
  &&  “ (((@Znth Z) (i) (s0) (0)) <= 49) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_block t0 start last ) ”
  &&  “ (edit_boundary t0 last ) ”
  &&  “ (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48))) ”
  &&  “ (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c) (0))) ”
  &&  “ ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start )) ”
  &&  (((remaining + (((Znth i s0 0) - 48 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth i s0 0) - 48 ) c 0))
  **  (IntArray.missing_i remaining ((Znth i s0 0) - 48 ) 0 2 c )
  **  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
.

Definition read_block_partial_solve_wit_12 :=
forall (s0: (@list Z)) (t0: (@list Z)) (olde: Z) (s: Z) (movable: Z) (n: Z) (start: Z) (block_end: Z) (remaining: Z) (c: (@list Z)) (last: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= start)) (PreH4 : (start < last)) (PreH5 : (last <= n)) (PreH6 : (start <= i)) (PreH7 : (i < last)) (PreH8 : (((@Zlength Z) (s0)) = n)) (PreH9 : (((@Zlength Z) (t0)) = n)) (PreH10 : (((@Zlength Z) (c)) = 2)) (PreH11 : (48 <= ((@Znth Z) (i) (s0) (0)))) (PreH12 : (((@Znth Z) (i) (s0) (0)) <= 49)) (PreH13 : (edit_binary_pair s0 t0 n )) (PreH14 : (edit_block t0 start last )) (PreH15 : (edit_boundary t0 last )) (PreH16 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48)))) (PreH17 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49)))) (PreH18 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH19 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH20 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start ))),
  (IntArray.full remaining 2 c )
  **  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < last) ”
  &&  “ (last <= n) ”
  &&  “ (start <= i) ”
  &&  “ (i < last) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (c)) = 2) ”
  &&  “ (48 <= ((@Znth Z) (i) (s0) (0))) ”
  &&  “ (((@Znth Z) (i) (s0) (0)) <= 49) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_block t0 start last ) ”
  &&  “ (edit_boundary t0 last ) ”
  &&  “ (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (48))) ”
  &&  “ (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (i) (s0))) (49))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c) (0))) ”
  &&  “ ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (i - start )) ”
  &&  (((remaining + (((Znth i s0 0) - 48 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i remaining ((Znth i s0 0) - 48 ) 0 2 c )
  **  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  ((block_end) # Int  |-> olde)
.

(*----- Function maximum_matches -----*)

Definition maximum_matches_safety_wit_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  ((( &( "end1" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  ((( &( "end2" ) )) # Int  |->_)
  **  ((( &( "end1" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_3 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  ((( &( "answer" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "count2" ) ) 2 )
  **  (IntArray.undef_full ( &( "count1" ) ) 2 )
  **  ((( &( "end2" ) )) # Int  |-> 0)
  **  ((( &( "end1" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_4 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  ((( &( "answer" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "count2" ) ) 2 )
  **  (IntArray.undef_full ( &( "count1" ) ) 2 )
  **  ((( &( "end2" ) )) # Int  |-> 0)
  **  ((( &( "end1" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_5 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  ((( &( "answer" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "count2" ) ) 2 )
  **  (IntArray.undef_full ( &( "count1" ) ) 2 )
  **  ((( &( "end2" ) )) # Int  |-> 0)
  **  ((( &( "end1" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_6 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "count1" ) ) 1 2 )
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "count2" ) ) 2 )
  **  ((( &( "end2" ) )) # Int  |-> 0)
  **  ((( &( "end1" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_7 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "count1" ) ) 1 2 )
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "count2" ) ) 2 )
  **  ((( &( "end2" ) )) # Int  |-> 0)
  **  ((( &( "end1" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_8 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "count2" ) ) 2 )
  **  ((( &( "end2" ) )) # Int  |-> 0)
  **  ((( &( "end1" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_9 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "count2" ) ) 2 )
  **  ((( &( "end2" ) )) # Int  |-> 0)
  **  ((( &( "end1" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_10 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  (((( &( "count2" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "count2" ) ) 1 2 )
  **  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "end2" ) )) # Int  |-> 0)
  **  ((( &( "end1" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_11 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  (((( &( "count2" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "count2" ) ) 1 2 )
  **  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "end2" ) )) # Int  |-> 0)
  **  ((( &( "end1" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_12 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  ((( &( "i" ) )) # Int  |->_)
  **  (((( &( "count2" ) ) + (1 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count2" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "end2" ) )) # Int  |-> 0)
  **  ((( &( "end1" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_13 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (i < end1)) (PreH6 : (end1 <= n)) (PreH7 : (i < end2)) (PreH8 : (end2 <= n)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= i)) (PreH11 : (((@Zlength Z) (u)) = n)) (PreH12 : (((@Zlength Z) (v)) = n)) (PreH13 : (((@Zlength Z) (p)) = n)) (PreH14 : (((@Zlength Z) (q)) = n)) (PreH15 : (((@Zlength Z) (c1)) = 2)) (PreH16 : (((@Zlength Z) (c2)) = 2)) (PreH17 : (edit_binary_pair u p n )) (PreH18 : (edit_binary_pair v q n )) (PreH19 : (edit_stock p i end1 c1 )) (PreH20 : (edit_stock q i end2 c2 )) (PreH21 : (edit_boundary p end1 )) (PreH22 : (edit_boundary q end2 )) (PreH23 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH24 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH25 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH27 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH28 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH29 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_14 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c1 0) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (i < end1)) (PreH7 : (end1 <= n)) (PreH8 : (i < end2)) (PreH9 : (end2 <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((@Zlength Z) (u)) = n)) (PreH13 : (((@Zlength Z) (v)) = n)) (PreH14 : (((@Zlength Z) (p)) = n)) (PreH15 : (((@Zlength Z) (q)) = n)) (PreH16 : (((@Zlength Z) (c1)) = 2)) (PreH17 : (((@Zlength Z) (c2)) = 2)) (PreH18 : (edit_binary_pair u p n )) (PreH19 : (edit_binary_pair v q n )) (PreH20 : (edit_stock p i end1 c1 )) (PreH21 : (edit_stock q i end2 c2 )) (PreH22 : (edit_boundary p end1 )) (PreH23 : (edit_boundary q end2 )) (PreH24 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH25 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH28 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH29 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH30 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_15 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_16 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_17 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c1 0) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (i < end1)) (PreH7 : (end1 <= n)) (PreH8 : (i < end2)) (PreH9 : (end2 <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((@Zlength Z) (u)) = n)) (PreH13 : (((@Zlength Z) (v)) = n)) (PreH14 : (((@Zlength Z) (p)) = n)) (PreH15 : (((@Zlength Z) (q)) = n)) (PreH16 : (((@Zlength Z) (c1)) = 2)) (PreH17 : (((@Zlength Z) (c2)) = 2)) (PreH18 : (edit_binary_pair u p n )) (PreH19 : (edit_binary_pair v q n )) (PreH20 : (edit_stock p i end1 c1 )) (PreH21 : (edit_stock q i end2 c2 )) (PreH22 : (edit_boundary p end1 )) (PreH23 : (edit_boundary q end2 )) (PreH24 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH25 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH28 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH29 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH30 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_18 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_19 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c1 0) <> 0)) (PreH2 : ((Znth 0 c2 0) = 0)) (PreH3 : ((Znth 0 c1 0) <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_20 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c1 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_21 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c1 0) = 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
|--
  “ False ”
.

Definition maximum_matches_safety_wit_22 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) = 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ False ”
.

Definition maximum_matches_safety_wit_23 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_24 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_25 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_26 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_27 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c1 0) = 0)) (PreH2 : ((Znth 0 c2 0) = 0)) (PreH3 : ((Znth 0 c1 0) <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_28 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c1 0) = 0)) (PreH2 : ((Znth 0 c2 0) = 0)) (PreH3 : ((Znth 0 c1 0) <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_29 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c1 0) = 0)) (PreH2 : ((Znth 1 c1 0) = 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ False ”
.

Definition maximum_matches_safety_wit_30 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) = 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_31 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) = 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_32 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c1 0) <> 0)) (PreH2 : ((Znth 1 c2 0) = 0)) (PreH3 : ((Znth 1 c1 0) <> 0)) (PreH4 : ((Znth 0 c1 0) = 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ False ”
.

Definition maximum_matches_safety_wit_33 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c1 0) <> 0)) (PreH2 : ((Znth 1 c1 0) = 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_34 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c1 0) <> 0)) (PreH2 : ((Znth 1 c1 0) = 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_35 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ False ”
.

Definition maximum_matches_safety_wit_36 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c1 0) = 0)) (PreH2 : ((Znth 1 c2 0) = 0)) (PreH3 : ((Znth 1 c1 0) <> 0)) (PreH4 : ((Znth 0 c1 0) = 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_37 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c1 0) = 0)) (PreH2 : ((Znth 1 c2 0) = 0)) (PreH3 : ((Znth 1 c1 0) <> 0)) (PreH4 : ((Znth 0 c1 0) = 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_matches_safety_wit_38 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ False ”
.

Definition maximum_matches_safety_wit_39 :=
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 0 c1 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 0 c1 0) - 1 )) ”
) \/
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 0 c1 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 0 c1 0) - 1 )) ”
).

Definition maximum_matches_safety_wit_39_split_goal_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 0 c1 0) - 1 ) <= INT_MAX) ”
.

Definition maximum_matches_safety_wit_39_split_goal_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((INT_MIN) <= ((Znth 0 c1 0) - 1 )) ”
.

Definition maximum_matches_safety_wit_40 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_41 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 1 c1 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 1 c1 0) - 1 )) ”
.

Definition maximum_matches_safety_wit_42 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_43 :=
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 1 c1 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 1 c1 0) - 1 )) ”
) \/
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 1 c1 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 1 c1 0) - 1 )) ”
).

Definition maximum_matches_safety_wit_43_split_goal_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 1 c1 0) - 1 ) <= INT_MAX) ”
.

Definition maximum_matches_safety_wit_43_split_goal_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((INT_MIN) <= ((Znth 1 c1 0) - 1 )) ”
.

Definition maximum_matches_safety_wit_44 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_45 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 0 c1 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 0 c1 0) - 1 )) ”
.

Definition maximum_matches_safety_wit_46 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_47 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 1 c1 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 1 c1 0) - 1 )) ”
.

Definition maximum_matches_safety_wit_48 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_49 :=
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 0 c2 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 0 c2 0) - 1 )) ”
) \/
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 0 c2 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 0 c2 0) - 1 )) ”
).

Definition maximum_matches_safety_wit_49_split_goal_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 0 c2 0) - 1 ) <= INT_MAX) ”
.

Definition maximum_matches_safety_wit_49_split_goal_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((INT_MIN) <= ((Znth 0 c2 0) - 1 )) ”
.

Definition maximum_matches_safety_wit_50 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_51 :=
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 1 c2 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 1 c2 0) - 1 )) ”
) \/
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 1 c2 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 1 c2 0) - 1 )) ”
).

Definition maximum_matches_safety_wit_51_split_goal_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 1 c2 0) - 1 ) <= INT_MAX) ”
.

Definition maximum_matches_safety_wit_51_split_goal_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((INT_MIN) <= ((Znth 1 c2 0) - 1 )) ”
.

Definition maximum_matches_safety_wit_52 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_53 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 1 c2 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 1 c2 0) - 1 )) ”
.

Definition maximum_matches_safety_wit_54 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_55 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 1 c2 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 1 c2 0) - 1 )) ”
.

Definition maximum_matches_safety_wit_56 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_57 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (((Znth 0 c2 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 0 c2 0) - 1 )) ”
.

Definition maximum_matches_safety_wit_58 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_59 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((answer + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + 1 )) ”
.

Definition maximum_matches_safety_wit_60 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((answer + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + 1 )) ”
.

Definition maximum_matches_safety_wit_61 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((answer + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + 1 )) ”
.

Definition maximum_matches_safety_wit_62 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((answer + 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + 0 )) ”
.

Definition maximum_matches_safety_wit_63 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((answer + 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + 0 )) ”
.

Definition maximum_matches_safety_wit_64 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition maximum_matches_safety_wit_65 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_66 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition maximum_matches_safety_wit_67 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_68 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition maximum_matches_safety_wit_69 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_70 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 0 ))
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition maximum_matches_safety_wit_71 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 0 ))
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_safety_wit_72 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 0 ))
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition maximum_matches_safety_wit_73 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "end1" ) )) # Int  |-> end1)
  **  ((( &( "end2" ) )) # Int  |-> end2)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 0 ))
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_matches_entail_wit_1 :=
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  (((( &( "count2" ) ) + (1 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count2" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  EX (c1: (@list Z))  (c2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p 0 0 c1 ) ”
  &&  “ (edit_stock q 0 0 c2 ) ”
  &&  “ (edit_boundary p 0 ) ”
  &&  “ (edit_boundary q 0 ) ”
  &&  “ (edit_frontier u v p q 0 0 0 c1 c2 0 ) ”
  &&  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
) \/
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z)  (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (u)) = n)) (PreH6 : (((@Zlength Z) (v)) = n)) (PreH7 : (((@Zlength Z) (p)) = n)) (PreH8 : (((@Zlength Z) (q)) = n)) (PreH9 : (edit_binary_pair u p n )) (PreH10 : (edit_binary_pair v q n )),
  (((( &( "count2" ) ) + (1 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count2" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
|--
  EX (c1: (@list Z))  (c2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p 0 0 c1 ) ”
  &&  “ (edit_stock q 0 0 c2 ) ”
  &&  “ (edit_boundary p 0 ) ”
  &&  “ (edit_boundary q 0 ) ”
  &&  “ (edit_frontier u v p q 0 0 0 c1 c2 0 ) ”
  &&  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
).

Definition maximum_matches_entail_wit_2_1 :=
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z)) (e_2: Z) (c_2: (@list Z))  (PreH1 : (i < e_2)) (PreH2 : (e_2 <= n)) (PreH3 : (((@Zlength Z) (v)) = n)) (PreH4 : (((@Zlength Z) (q)) = n)) (PreH5 : (((@Zlength Z) (c_2)) = 2)) (PreH6 : (edit_block q i e_2 )) (PreH7 : (((@Znth Z) (0) (c_2) (0)) = (edit_count (((@sublist Z) (i) (e_2) (v))) (48)))) (PreH8 : (((@Znth Z) (1) (c_2) (0)) = (edit_count (((@sublist Z) (i) (e_2) (v))) (49)))) (PreH9 : (0 <= ((@Znth Z) (0) (c_2) (0)))) (PreH10 : (0 <= ((@Znth Z) (1) (c_2) (0)))) (PreH11 : ((((@Znth Z) (0) (c_2) (0)) + ((@Znth Z) (1) (c_2) (0)) ) = (e_2 - i ))) (PreH12 : (edit_boundary q e_2 )) (PreH13 : (i = end2)) (PreH14 : (i < e)) (PreH15 : (e <= n)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (c)) = 2)) (PreH19 : (edit_block p i e )) (PreH20 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (48)))) (PreH21 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (49)))) (PreH22 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH23 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH24 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH25 : (edit_boundary p e )) (PreH26 : (i = end1)) (PreH27 : (i < n)) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000)) (PreH30 : (0 <= i)) (PreH31 : (i <= n)) (PreH32 : (i <= end1)) (PreH33 : (end1 <= n)) (PreH34 : (i <= end2)) (PreH35 : (end2 <= n)) (PreH36 : (0 <= answer)) (PreH37 : (answer <= i)) (PreH38 : (((@Zlength Z) (u)) = n)) (PreH39 : (((@Zlength Z) (v)) = n)) (PreH40 : (((@Zlength Z) (p)) = n)) (PreH41 : (((@Zlength Z) (q)) = n)) (PreH42 : (((@Zlength Z) (c1)) = 2)) (PreH43 : (((@Zlength Z) (c2)) = 2)) (PreH44 : (edit_binary_pair u p n )) (PreH45 : (edit_binary_pair v q n )) (PreH46 : (edit_stock p i end1 c1 )) (PreH47 : (edit_stock q i end2 c2 )) (PreH48 : (edit_boundary p end1 )) (PreH49 : (edit_boundary q end2 )) (PreH50 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (CharArray.full s2 n v )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c_2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full t1 n p )
  **  (IntArray.full ( &( "count1" ) ) 2 c )
|--
  EX (c1_2: (@list Z))  (c2_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < e) ”
  &&  “ (e <= n) ”
  &&  “ (i < e_2) ”
  &&  “ (e_2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1_2)) = 2) ”
  &&  “ (((@Zlength Z) (c2_2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i e c1_2 ) ”
  &&  “ (edit_stock q i e_2 c2_2 ) ”
  &&  “ (edit_boundary p e ) ”
  &&  “ (edit_boundary q e_2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1_2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1_2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2_2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2_2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1_2) (0)) + ((@Znth Z) (1) (c1_2) (0)) ) = (e - i )) ”
  &&  “ ((((@Znth Z) (0) (c2_2) (0)) + ((@Znth Z) (1) (c2_2) (0)) ) = (e_2 - i )) ”
  &&  “ (edit_frontier u v p q i e e_2 c1_2 c2_2 answer ) ”
  &&  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count1" ) ) 2 c1_2 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2_2 )
) \/
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z)) (e_2: Z) (c_2: (@list Z))  (PreH1 : (i < e_2)) (PreH2 : (e_2 <= n)) (PreH3 : (((@Zlength Z) (v)) = n)) (PreH4 : (((@Zlength Z) (q)) = n)) (PreH5 : (((@Zlength Z) (c_2)) = 2)) (PreH6 : (edit_block q i e_2 )) (PreH7 : (((@Znth Z) (0) (c_2) (0)) = (edit_count (((@sublist Z) (i) (e_2) (v))) (48)))) (PreH8 : (((@Znth Z) (1) (c_2) (0)) = (edit_count (((@sublist Z) (i) (e_2) (v))) (49)))) (PreH9 : (0 <= ((@Znth Z) (0) (c_2) (0)))) (PreH10 : (0 <= ((@Znth Z) (1) (c_2) (0)))) (PreH11 : ((((@Znth Z) (0) (c_2) (0)) + ((@Znth Z) (1) (c_2) (0)) ) = (e_2 - i ))) (PreH12 : (edit_boundary q e_2 )) (PreH13 : (i = end2)) (PreH14 : (i < e)) (PreH15 : (e <= n)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (c)) = 2)) (PreH19 : (edit_block p i e )) (PreH20 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (48)))) (PreH21 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (49)))) (PreH22 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH23 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH24 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH25 : (edit_boundary p e )) (PreH26 : (i = end1)) (PreH27 : (i < n)) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000)) (PreH30 : (0 <= i)) (PreH31 : (i <= n)) (PreH32 : (i <= end1)) (PreH33 : (end1 <= n)) (PreH34 : (i <= end2)) (PreH35 : (end2 <= n)) (PreH36 : (0 <= answer)) (PreH37 : (answer <= i)) (PreH38 : (((@Zlength Z) (u)) = n)) (PreH39 : (((@Zlength Z) (v)) = n)) (PreH40 : (((@Zlength Z) (p)) = n)) (PreH41 : (((@Zlength Z) (q)) = n)) (PreH42 : (((@Zlength Z) (c1)) = 2)) (PreH43 : (((@Zlength Z) (c2)) = 2)) (PreH44 : (edit_binary_pair u p n )) (PreH45 : (edit_binary_pair v q n )) (PreH46 : (edit_stock p i end1 c1 )) (PreH47 : (edit_stock q i end2 c2 )) (PreH48 : (edit_boundary p end1 )) (PreH49 : (edit_boundary q end2 )) (PreH50 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  TT && emp 
|--
  “ (edit_frontier u v p q i e e_2 c c_2 answer ) ”
  &&  “ (edit_stock q i e_2 c_2 ) ”
  &&  “ (edit_stock p i e c ) ”
  &&  emp
).

Definition maximum_matches_entail_wit_2_1_split_goal_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z)) (e_2: Z) (c_2: (@list Z))  (PreH1 : (i < e_2)) (PreH2 : (e_2 <= n)) (PreH3 : (((@Zlength Z) (v)) = n)) (PreH4 : (((@Zlength Z) (q)) = n)) (PreH5 : (((@Zlength Z) (c_2)) = 2)) (PreH6 : (edit_block q i e_2 )) (PreH7 : (((@Znth Z) (0) (c_2) (0)) = (edit_count (((@sublist Z) (i) (e_2) (v))) (48)))) (PreH8 : (((@Znth Z) (1) (c_2) (0)) = (edit_count (((@sublist Z) (i) (e_2) (v))) (49)))) (PreH9 : (0 <= ((@Znth Z) (0) (c_2) (0)))) (PreH10 : (0 <= ((@Znth Z) (1) (c_2) (0)))) (PreH11 : ((((@Znth Z) (0) (c_2) (0)) + ((@Znth Z) (1) (c_2) (0)) ) = (e_2 - i ))) (PreH12 : (edit_boundary q e_2 )) (PreH13 : (i = end2)) (PreH14 : (i < e)) (PreH15 : (e <= n)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (c)) = 2)) (PreH19 : (edit_block p i e )) (PreH20 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (48)))) (PreH21 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (49)))) (PreH22 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH23 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH24 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH25 : (edit_boundary p e )) (PreH26 : (i = end1)) (PreH27 : (i < n)) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000)) (PreH30 : (0 <= i)) (PreH31 : (i <= n)) (PreH32 : (i <= end1)) (PreH33 : (end1 <= n)) (PreH34 : (i <= end2)) (PreH35 : (end2 <= n)) (PreH36 : (0 <= answer)) (PreH37 : (answer <= i)) (PreH38 : (((@Zlength Z) (u)) = n)) (PreH39 : (((@Zlength Z) (v)) = n)) (PreH40 : (((@Zlength Z) (p)) = n)) (PreH41 : (((@Zlength Z) (q)) = n)) (PreH42 : (((@Zlength Z) (c1)) = 2)) (PreH43 : (((@Zlength Z) (c2)) = 2)) (PreH44 : (edit_binary_pair u p n )) (PreH45 : (edit_binary_pair v q n )) (PreH46 : (edit_stock p i end1 c1 )) (PreH47 : (edit_stock q i end2 c2 )) (PreH48 : (edit_boundary p end1 )) (PreH49 : (edit_boundary q end2 )) (PreH50 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_frontier u v p q i e e_2 c c_2 answer )
.

Definition maximum_matches_entail_wit_2_1_split_goal_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z)) (e_2: Z) (c_2: (@list Z))  (PreH1 : (i < e_2)) (PreH2 : (e_2 <= n)) (PreH3 : (((@Zlength Z) (v)) = n)) (PreH4 : (((@Zlength Z) (q)) = n)) (PreH5 : (((@Zlength Z) (c_2)) = 2)) (PreH6 : (edit_block q i e_2 )) (PreH7 : (((@Znth Z) (0) (c_2) (0)) = (edit_count (((@sublist Z) (i) (e_2) (v))) (48)))) (PreH8 : (((@Znth Z) (1) (c_2) (0)) = (edit_count (((@sublist Z) (i) (e_2) (v))) (49)))) (PreH9 : (0 <= ((@Znth Z) (0) (c_2) (0)))) (PreH10 : (0 <= ((@Znth Z) (1) (c_2) (0)))) (PreH11 : ((((@Znth Z) (0) (c_2) (0)) + ((@Znth Z) (1) (c_2) (0)) ) = (e_2 - i ))) (PreH12 : (edit_boundary q e_2 )) (PreH13 : (i = end2)) (PreH14 : (i < e)) (PreH15 : (e <= n)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (c)) = 2)) (PreH19 : (edit_block p i e )) (PreH20 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (48)))) (PreH21 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (49)))) (PreH22 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH23 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH24 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH25 : (edit_boundary p e )) (PreH26 : (i = end1)) (PreH27 : (i < n)) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000)) (PreH30 : (0 <= i)) (PreH31 : (i <= n)) (PreH32 : (i <= end1)) (PreH33 : (end1 <= n)) (PreH34 : (i <= end2)) (PreH35 : (end2 <= n)) (PreH36 : (0 <= answer)) (PreH37 : (answer <= i)) (PreH38 : (((@Zlength Z) (u)) = n)) (PreH39 : (((@Zlength Z) (v)) = n)) (PreH40 : (((@Zlength Z) (p)) = n)) (PreH41 : (((@Zlength Z) (q)) = n)) (PreH42 : (((@Zlength Z) (c1)) = 2)) (PreH43 : (((@Zlength Z) (c2)) = 2)) (PreH44 : (edit_binary_pair u p n )) (PreH45 : (edit_binary_pair v q n )) (PreH46 : (edit_stock p i end1 c1 )) (PreH47 : (edit_stock q i end2 c2 )) (PreH48 : (edit_boundary p end1 )) (PreH49 : (edit_boundary q end2 )) (PreH50 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_stock q i e_2 c_2 )
.

Definition maximum_matches_entail_wit_2_1_split_goal_3 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z)) (e_2: Z) (c_2: (@list Z))  (PreH1 : (i < e_2)) (PreH2 : (e_2 <= n)) (PreH3 : (((@Zlength Z) (v)) = n)) (PreH4 : (((@Zlength Z) (q)) = n)) (PreH5 : (((@Zlength Z) (c_2)) = 2)) (PreH6 : (edit_block q i e_2 )) (PreH7 : (((@Znth Z) (0) (c_2) (0)) = (edit_count (((@sublist Z) (i) (e_2) (v))) (48)))) (PreH8 : (((@Znth Z) (1) (c_2) (0)) = (edit_count (((@sublist Z) (i) (e_2) (v))) (49)))) (PreH9 : (0 <= ((@Znth Z) (0) (c_2) (0)))) (PreH10 : (0 <= ((@Znth Z) (1) (c_2) (0)))) (PreH11 : ((((@Znth Z) (0) (c_2) (0)) + ((@Znth Z) (1) (c_2) (0)) ) = (e_2 - i ))) (PreH12 : (edit_boundary q e_2 )) (PreH13 : (i = end2)) (PreH14 : (i < e)) (PreH15 : (e <= n)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (c)) = 2)) (PreH19 : (edit_block p i e )) (PreH20 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (48)))) (PreH21 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (49)))) (PreH22 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH23 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH24 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH25 : (edit_boundary p e )) (PreH26 : (i = end1)) (PreH27 : (i < n)) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000)) (PreH30 : (0 <= i)) (PreH31 : (i <= n)) (PreH32 : (i <= end1)) (PreH33 : (end1 <= n)) (PreH34 : (i <= end2)) (PreH35 : (end2 <= n)) (PreH36 : (0 <= answer)) (PreH37 : (answer <= i)) (PreH38 : (((@Zlength Z) (u)) = n)) (PreH39 : (((@Zlength Z) (v)) = n)) (PreH40 : (((@Zlength Z) (p)) = n)) (PreH41 : (((@Zlength Z) (q)) = n)) (PreH42 : (((@Zlength Z) (c1)) = 2)) (PreH43 : (((@Zlength Z) (c2)) = 2)) (PreH44 : (edit_binary_pair u p n )) (PreH45 : (edit_binary_pair v q n )) (PreH46 : (edit_stock p i end1 c1 )) (PreH47 : (edit_stock q i end2 c2 )) (PreH48 : (edit_boundary p end1 )) (PreH49 : (edit_boundary q end2 )) (PreH50 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_stock p i e c )
.

Definition maximum_matches_entail_wit_2_2 :=
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z))  (PreH1 : (i < e)) (PreH2 : (e <= n)) (PreH3 : (((@Zlength Z) (v)) = n)) (PreH4 : (((@Zlength Z) (q)) = n)) (PreH5 : (((@Zlength Z) (c)) = 2)) (PreH6 : (edit_block q i e )) (PreH7 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (v))) (48)))) (PreH8 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (v))) (49)))) (PreH9 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH10 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH11 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH12 : (edit_boundary q e )) (PreH13 : (i = end2)) (PreH14 : (i <> end1)) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (i <= end1)) (PreH21 : (end1 <= n)) (PreH22 : (i <= end2)) (PreH23 : (end2 <= n)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= i)) (PreH26 : (((@Zlength Z) (u)) = n)) (PreH27 : (((@Zlength Z) (v)) = n)) (PreH28 : (((@Zlength Z) (p)) = n)) (PreH29 : (((@Zlength Z) (q)) = n)) (PreH30 : (((@Zlength Z) (c1)) = 2)) (PreH31 : (((@Zlength Z) (c2)) = 2)) (PreH32 : (edit_binary_pair u p n )) (PreH33 : (edit_binary_pair v q n )) (PreH34 : (edit_stock p i end1 c1 )) (PreH35 : (edit_stock q i end2 c2 )) (PreH36 : (edit_boundary p end1 )) (PreH37 : (edit_boundary q end2 )) (PreH38 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (CharArray.full s2 n v )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c )
  **  (CharArray.full s1 n u )
  **  (CharArray.full t1 n p )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
|--
  EX (c1_2: (@list Z))  (c2_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < e) ”
  &&  “ (e <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1_2)) = 2) ”
  &&  “ (((@Zlength Z) (c2_2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1_2 ) ”
  &&  “ (edit_stock q i e c2_2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q e ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1_2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1_2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2_2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2_2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1_2) (0)) + ((@Znth Z) (1) (c1_2) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2_2) (0)) + ((@Znth Z) (1) (c2_2) (0)) ) = (e - i )) ”
  &&  “ (edit_frontier u v p q i end1 e c1_2 c2_2 answer ) ”
  &&  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count1" ) ) 2 c1_2 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2_2 )
) \/
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z))  (PreH1 : (i < e)) (PreH2 : (e <= n)) (PreH3 : (((@Zlength Z) (v)) = n)) (PreH4 : (((@Zlength Z) (q)) = n)) (PreH5 : (((@Zlength Z) (c)) = 2)) (PreH6 : (edit_block q i e )) (PreH7 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (v))) (48)))) (PreH8 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (v))) (49)))) (PreH9 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH10 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH11 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH12 : (edit_boundary q e )) (PreH13 : (i = end2)) (PreH14 : (i <> end1)) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (i <= end1)) (PreH21 : (end1 <= n)) (PreH22 : (i <= end2)) (PreH23 : (end2 <= n)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= i)) (PreH26 : (((@Zlength Z) (u)) = n)) (PreH27 : (((@Zlength Z) (v)) = n)) (PreH28 : (((@Zlength Z) (p)) = n)) (PreH29 : (((@Zlength Z) (q)) = n)) (PreH30 : (((@Zlength Z) (c1)) = 2)) (PreH31 : (((@Zlength Z) (c2)) = 2)) (PreH32 : (edit_binary_pair u p n )) (PreH33 : (edit_binary_pair v q n )) (PreH34 : (edit_stock p i end1 c1 )) (PreH35 : (edit_stock q i end2 c2 )) (PreH36 : (edit_boundary p end1 )) (PreH37 : (edit_boundary q end2 )) (PreH38 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  TT && emp 
|--
  “ (edit_frontier u v p q i end1 e c1 c answer ) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (edit_stock q i e c ) ”
  &&  emp
).

Definition maximum_matches_entail_wit_2_2_split_goal_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z))  (PreH1 : (i < e)) (PreH2 : (e <= n)) (PreH3 : (((@Zlength Z) (v)) = n)) (PreH4 : (((@Zlength Z) (q)) = n)) (PreH5 : (((@Zlength Z) (c)) = 2)) (PreH6 : (edit_block q i e )) (PreH7 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (v))) (48)))) (PreH8 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (v))) (49)))) (PreH9 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH10 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH11 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH12 : (edit_boundary q e )) (PreH13 : (i = end2)) (PreH14 : (i <> end1)) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (i <= end1)) (PreH21 : (end1 <= n)) (PreH22 : (i <= end2)) (PreH23 : (end2 <= n)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= i)) (PreH26 : (((@Zlength Z) (u)) = n)) (PreH27 : (((@Zlength Z) (v)) = n)) (PreH28 : (((@Zlength Z) (p)) = n)) (PreH29 : (((@Zlength Z) (q)) = n)) (PreH30 : (((@Zlength Z) (c1)) = 2)) (PreH31 : (((@Zlength Z) (c2)) = 2)) (PreH32 : (edit_binary_pair u p n )) (PreH33 : (edit_binary_pair v q n )) (PreH34 : (edit_stock p i end1 c1 )) (PreH35 : (edit_stock q i end2 c2 )) (PreH36 : (edit_boundary p end1 )) (PreH37 : (edit_boundary q end2 )) (PreH38 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_frontier u v p q i end1 e c1 c answer )
.

Definition maximum_matches_entail_wit_2_2_split_goal_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z))  (PreH1 : (i < e)) (PreH2 : (e <= n)) (PreH3 : (((@Zlength Z) (v)) = n)) (PreH4 : (((@Zlength Z) (q)) = n)) (PreH5 : (((@Zlength Z) (c)) = 2)) (PreH6 : (edit_block q i e )) (PreH7 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (v))) (48)))) (PreH8 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (v))) (49)))) (PreH9 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH10 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH11 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH12 : (edit_boundary q e )) (PreH13 : (i = end2)) (PreH14 : (i <> end1)) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (i <= end1)) (PreH21 : (end1 <= n)) (PreH22 : (i <= end2)) (PreH23 : (end2 <= n)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= i)) (PreH26 : (((@Zlength Z) (u)) = n)) (PreH27 : (((@Zlength Z) (v)) = n)) (PreH28 : (((@Zlength Z) (p)) = n)) (PreH29 : (((@Zlength Z) (q)) = n)) (PreH30 : (((@Zlength Z) (c1)) = 2)) (PreH31 : (((@Zlength Z) (c2)) = 2)) (PreH32 : (edit_binary_pair u p n )) (PreH33 : (edit_binary_pair v q n )) (PreH34 : (edit_stock p i end1 c1 )) (PreH35 : (edit_stock q i end2 c2 )) (PreH36 : (edit_boundary p end1 )) (PreH37 : (edit_boundary q end2 )) (PreH38 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))
.

Definition maximum_matches_entail_wit_2_2_split_goal_3 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z))  (PreH1 : (i < e)) (PreH2 : (e <= n)) (PreH3 : (((@Zlength Z) (v)) = n)) (PreH4 : (((@Zlength Z) (q)) = n)) (PreH5 : (((@Zlength Z) (c)) = 2)) (PreH6 : (edit_block q i e )) (PreH7 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (v))) (48)))) (PreH8 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (v))) (49)))) (PreH9 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH10 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH11 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH12 : (edit_boundary q e )) (PreH13 : (i = end2)) (PreH14 : (i <> end1)) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (i <= end1)) (PreH21 : (end1 <= n)) (PreH22 : (i <= end2)) (PreH23 : (end2 <= n)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= i)) (PreH26 : (((@Zlength Z) (u)) = n)) (PreH27 : (((@Zlength Z) (v)) = n)) (PreH28 : (((@Zlength Z) (p)) = n)) (PreH29 : (((@Zlength Z) (q)) = n)) (PreH30 : (((@Zlength Z) (c1)) = 2)) (PreH31 : (((@Zlength Z) (c2)) = 2)) (PreH32 : (edit_binary_pair u p n )) (PreH33 : (edit_binary_pair v q n )) (PreH34 : (edit_stock p i end1 c1 )) (PreH35 : (edit_stock q i end2 c2 )) (PreH36 : (edit_boundary p end1 )) (PreH37 : (edit_boundary q end2 )) (PreH38 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (0 <= ((@Znth Z) (1) (c1) (0)))
.

Definition maximum_matches_entail_wit_2_2_split_goal_4 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z))  (PreH1 : (i < e)) (PreH2 : (e <= n)) (PreH3 : (((@Zlength Z) (v)) = n)) (PreH4 : (((@Zlength Z) (q)) = n)) (PreH5 : (((@Zlength Z) (c)) = 2)) (PreH6 : (edit_block q i e )) (PreH7 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (v))) (48)))) (PreH8 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (v))) (49)))) (PreH9 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH10 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH11 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH12 : (edit_boundary q e )) (PreH13 : (i = end2)) (PreH14 : (i <> end1)) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (i <= end1)) (PreH21 : (end1 <= n)) (PreH22 : (i <= end2)) (PreH23 : (end2 <= n)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= i)) (PreH26 : (((@Zlength Z) (u)) = n)) (PreH27 : (((@Zlength Z) (v)) = n)) (PreH28 : (((@Zlength Z) (p)) = n)) (PreH29 : (((@Zlength Z) (q)) = n)) (PreH30 : (((@Zlength Z) (c1)) = 2)) (PreH31 : (((@Zlength Z) (c2)) = 2)) (PreH32 : (edit_binary_pair u p n )) (PreH33 : (edit_binary_pair v q n )) (PreH34 : (edit_stock p i end1 c1 )) (PreH35 : (edit_stock q i end2 c2 )) (PreH36 : (edit_boundary p end1 )) (PreH37 : (edit_boundary q end2 )) (PreH38 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (0 <= ((@Znth Z) (0) (c1) (0)))
.

Definition maximum_matches_entail_wit_2_2_split_goal_5 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z))  (PreH1 : (i < e)) (PreH2 : (e <= n)) (PreH3 : (((@Zlength Z) (v)) = n)) (PreH4 : (((@Zlength Z) (q)) = n)) (PreH5 : (((@Zlength Z) (c)) = 2)) (PreH6 : (edit_block q i e )) (PreH7 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (v))) (48)))) (PreH8 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (v))) (49)))) (PreH9 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH10 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH11 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH12 : (edit_boundary q e )) (PreH13 : (i = end2)) (PreH14 : (i <> end1)) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (i <= end1)) (PreH21 : (end1 <= n)) (PreH22 : (i <= end2)) (PreH23 : (end2 <= n)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= i)) (PreH26 : (((@Zlength Z) (u)) = n)) (PreH27 : (((@Zlength Z) (v)) = n)) (PreH28 : (((@Zlength Z) (p)) = n)) (PreH29 : (((@Zlength Z) (q)) = n)) (PreH30 : (((@Zlength Z) (c1)) = 2)) (PreH31 : (((@Zlength Z) (c2)) = 2)) (PreH32 : (edit_binary_pair u p n )) (PreH33 : (edit_binary_pair v q n )) (PreH34 : (edit_stock p i end1 c1 )) (PreH35 : (edit_stock q i end2 c2 )) (PreH36 : (edit_boundary p end1 )) (PreH37 : (edit_boundary q end2 )) (PreH38 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_stock q i e c )
.

Definition maximum_matches_entail_wit_2_3 :=
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z))  (PreH1 : (i <> end2)) (PreH2 : (i < e)) (PreH3 : (e <= n)) (PreH4 : (((@Zlength Z) (u)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (c)) = 2)) (PreH7 : (edit_block p i e )) (PreH8 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (48)))) (PreH9 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (49)))) (PreH10 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH11 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH12 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH13 : (edit_boundary p e )) (PreH14 : (i = end1)) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (i <= end1)) (PreH21 : (end1 <= n)) (PreH22 : (i <= end2)) (PreH23 : (end2 <= n)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= i)) (PreH26 : (((@Zlength Z) (u)) = n)) (PreH27 : (((@Zlength Z) (v)) = n)) (PreH28 : (((@Zlength Z) (p)) = n)) (PreH29 : (((@Zlength Z) (q)) = n)) (PreH30 : (((@Zlength Z) (c1)) = 2)) (PreH31 : (((@Zlength Z) (c2)) = 2)) (PreH32 : (edit_binary_pair u p n )) (PreH33 : (edit_binary_pair v q n )) (PreH34 : (edit_stock p i end1 c1 )) (PreH35 : (edit_stock q i end2 c2 )) (PreH36 : (edit_boundary p end1 )) (PreH37 : (edit_boundary q end2 )) (PreH38 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (CharArray.full s1 n u )
  **  (CharArray.full t1 n p )
  **  (IntArray.full ( &( "count1" ) ) 2 c )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
|--
  EX (c1_2: (@list Z))  (c2_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < e) ”
  &&  “ (e <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1_2)) = 2) ”
  &&  “ (((@Zlength Z) (c2_2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i e c1_2 ) ”
  &&  “ (edit_stock q i end2 c2_2 ) ”
  &&  “ (edit_boundary p e ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1_2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1_2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2_2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2_2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1_2) (0)) + ((@Znth Z) (1) (c1_2) (0)) ) = (e - i )) ”
  &&  “ ((((@Znth Z) (0) (c2_2) (0)) + ((@Znth Z) (1) (c2_2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i e end2 c1_2 c2_2 answer ) ”
  &&  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count1" ) ) 2 c1_2 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2_2 )
) \/
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z))  (PreH1 : (i <> end2)) (PreH2 : (i < e)) (PreH3 : (e <= n)) (PreH4 : (((@Zlength Z) (u)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (c)) = 2)) (PreH7 : (edit_block p i e )) (PreH8 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (48)))) (PreH9 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (49)))) (PreH10 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH11 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH12 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH13 : (edit_boundary p e )) (PreH14 : (i = end1)) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (i <= end1)) (PreH21 : (end1 <= n)) (PreH22 : (i <= end2)) (PreH23 : (end2 <= n)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= i)) (PreH26 : (((@Zlength Z) (u)) = n)) (PreH27 : (((@Zlength Z) (v)) = n)) (PreH28 : (((@Zlength Z) (p)) = n)) (PreH29 : (((@Zlength Z) (q)) = n)) (PreH30 : (((@Zlength Z) (c1)) = 2)) (PreH31 : (((@Zlength Z) (c2)) = 2)) (PreH32 : (edit_binary_pair u p n )) (PreH33 : (edit_binary_pair v q n )) (PreH34 : (edit_stock p i end1 c1 )) (PreH35 : (edit_stock q i end2 c2 )) (PreH36 : (edit_boundary p end1 )) (PreH37 : (edit_boundary q end2 )) (PreH38 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  TT && emp 
|--
  “ (edit_frontier u v p q i e end2 c c2 answer ) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (edit_stock p i e c ) ”
  &&  emp
).

Definition maximum_matches_entail_wit_2_3_split_goal_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z))  (PreH1 : (i <> end2)) (PreH2 : (i < e)) (PreH3 : (e <= n)) (PreH4 : (((@Zlength Z) (u)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (c)) = 2)) (PreH7 : (edit_block p i e )) (PreH8 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (48)))) (PreH9 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (49)))) (PreH10 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH11 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH12 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH13 : (edit_boundary p e )) (PreH14 : (i = end1)) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (i <= end1)) (PreH21 : (end1 <= n)) (PreH22 : (i <= end2)) (PreH23 : (end2 <= n)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= i)) (PreH26 : (((@Zlength Z) (u)) = n)) (PreH27 : (((@Zlength Z) (v)) = n)) (PreH28 : (((@Zlength Z) (p)) = n)) (PreH29 : (((@Zlength Z) (q)) = n)) (PreH30 : (((@Zlength Z) (c1)) = 2)) (PreH31 : (((@Zlength Z) (c2)) = 2)) (PreH32 : (edit_binary_pair u p n )) (PreH33 : (edit_binary_pair v q n )) (PreH34 : (edit_stock p i end1 c1 )) (PreH35 : (edit_stock q i end2 c2 )) (PreH36 : (edit_boundary p end1 )) (PreH37 : (edit_boundary q end2 )) (PreH38 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_frontier u v p q i e end2 c c2 answer )
.

Definition maximum_matches_entail_wit_2_3_split_goal_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z))  (PreH1 : (i <> end2)) (PreH2 : (i < e)) (PreH3 : (e <= n)) (PreH4 : (((@Zlength Z) (u)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (c)) = 2)) (PreH7 : (edit_block p i e )) (PreH8 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (48)))) (PreH9 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (49)))) (PreH10 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH11 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH12 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH13 : (edit_boundary p e )) (PreH14 : (i = end1)) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (i <= end1)) (PreH21 : (end1 <= n)) (PreH22 : (i <= end2)) (PreH23 : (end2 <= n)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= i)) (PreH26 : (((@Zlength Z) (u)) = n)) (PreH27 : (((@Zlength Z) (v)) = n)) (PreH28 : (((@Zlength Z) (p)) = n)) (PreH29 : (((@Zlength Z) (q)) = n)) (PreH30 : (((@Zlength Z) (c1)) = 2)) (PreH31 : (((@Zlength Z) (c2)) = 2)) (PreH32 : (edit_binary_pair u p n )) (PreH33 : (edit_binary_pair v q n )) (PreH34 : (edit_stock p i end1 c1 )) (PreH35 : (edit_stock q i end2 c2 )) (PreH36 : (edit_boundary p end1 )) (PreH37 : (edit_boundary q end2 )) (PreH38 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))
.

Definition maximum_matches_entail_wit_2_3_split_goal_3 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z))  (PreH1 : (i <> end2)) (PreH2 : (i < e)) (PreH3 : (e <= n)) (PreH4 : (((@Zlength Z) (u)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (c)) = 2)) (PreH7 : (edit_block p i e )) (PreH8 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (48)))) (PreH9 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (49)))) (PreH10 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH11 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH12 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH13 : (edit_boundary p e )) (PreH14 : (i = end1)) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (i <= end1)) (PreH21 : (end1 <= n)) (PreH22 : (i <= end2)) (PreH23 : (end2 <= n)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= i)) (PreH26 : (((@Zlength Z) (u)) = n)) (PreH27 : (((@Zlength Z) (v)) = n)) (PreH28 : (((@Zlength Z) (p)) = n)) (PreH29 : (((@Zlength Z) (q)) = n)) (PreH30 : (((@Zlength Z) (c1)) = 2)) (PreH31 : (((@Zlength Z) (c2)) = 2)) (PreH32 : (edit_binary_pair u p n )) (PreH33 : (edit_binary_pair v q n )) (PreH34 : (edit_stock p i end1 c1 )) (PreH35 : (edit_stock q i end2 c2 )) (PreH36 : (edit_boundary p end1 )) (PreH37 : (edit_boundary q end2 )) (PreH38 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (0 <= ((@Znth Z) (1) (c2) (0)))
.

Definition maximum_matches_entail_wit_2_3_split_goal_4 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z))  (PreH1 : (i <> end2)) (PreH2 : (i < e)) (PreH3 : (e <= n)) (PreH4 : (((@Zlength Z) (u)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (c)) = 2)) (PreH7 : (edit_block p i e )) (PreH8 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (48)))) (PreH9 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (49)))) (PreH10 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH11 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH12 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH13 : (edit_boundary p e )) (PreH14 : (i = end1)) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (i <= end1)) (PreH21 : (end1 <= n)) (PreH22 : (i <= end2)) (PreH23 : (end2 <= n)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= i)) (PreH26 : (((@Zlength Z) (u)) = n)) (PreH27 : (((@Zlength Z) (v)) = n)) (PreH28 : (((@Zlength Z) (p)) = n)) (PreH29 : (((@Zlength Z) (q)) = n)) (PreH30 : (((@Zlength Z) (c1)) = 2)) (PreH31 : (((@Zlength Z) (c2)) = 2)) (PreH32 : (edit_binary_pair u p n )) (PreH33 : (edit_binary_pair v q n )) (PreH34 : (edit_stock p i end1 c1 )) (PreH35 : (edit_stock q i end2 c2 )) (PreH36 : (edit_boundary p end1 )) (PreH37 : (edit_boundary q end2 )) (PreH38 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (0 <= ((@Znth Z) (0) (c2) (0)))
.

Definition maximum_matches_entail_wit_2_3_split_goal_5 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z))  (PreH1 : (i <> end2)) (PreH2 : (i < e)) (PreH3 : (e <= n)) (PreH4 : (((@Zlength Z) (u)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (c)) = 2)) (PreH7 : (edit_block p i e )) (PreH8 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (48)))) (PreH9 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (49)))) (PreH10 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH11 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH12 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH13 : (edit_boundary p e )) (PreH14 : (i = end1)) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (i <= end1)) (PreH21 : (end1 <= n)) (PreH22 : (i <= end2)) (PreH23 : (end2 <= n)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= i)) (PreH26 : (((@Zlength Z) (u)) = n)) (PreH27 : (((@Zlength Z) (v)) = n)) (PreH28 : (((@Zlength Z) (p)) = n)) (PreH29 : (((@Zlength Z) (q)) = n)) (PreH30 : (((@Zlength Z) (c1)) = 2)) (PreH31 : (((@Zlength Z) (c2)) = 2)) (PreH32 : (edit_binary_pair u p n )) (PreH33 : (edit_binary_pair v q n )) (PreH34 : (edit_stock p i end1 c1 )) (PreH35 : (edit_stock q i end2 c2 )) (PreH36 : (edit_boundary p end1 )) (PreH37 : (edit_boundary q end2 )) (PreH38 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_stock p i e c )
.

Definition maximum_matches_entail_wit_2_4 :=
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : (i <> end2)) (PreH2 : (i <> end1)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= end1)) (PreH9 : (end1 <= n)) (PreH10 : (i <= end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
|--
  EX (c1_2: (@list Z))  (c2_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1_2)) = 2) ”
  &&  “ (((@Zlength Z) (c2_2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1_2 ) ”
  &&  “ (edit_stock q i end2 c2_2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1_2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1_2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2_2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2_2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1_2) (0)) + ((@Znth Z) (1) (c1_2) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2_2) (0)) + ((@Znth Z) (1) (c2_2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1_2 c2_2 answer ) ”
  &&  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count1" ) ) 2 c1_2 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2_2 )
) \/
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : (i <> end2)) (PreH2 : (i <> end1)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= end1)) (PreH9 : (end1 <= n)) (PreH10 : (i <= end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  TT && emp 
|--
  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  emp
).

Definition maximum_matches_entail_wit_2_4_split_goal_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : (i <> end2)) (PreH2 : (i <> end1)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= end1)) (PreH9 : (end1 <= n)) (PreH10 : (i <= end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))
.

Definition maximum_matches_entail_wit_2_4_split_goal_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : (i <> end2)) (PreH2 : (i <> end1)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= end1)) (PreH9 : (end1 <= n)) (PreH10 : (i <= end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))
.

Definition maximum_matches_entail_wit_2_4_split_goal_3 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : (i <> end2)) (PreH2 : (i <> end1)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= end1)) (PreH9 : (end1 <= n)) (PreH10 : (i <= end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (0 <= ((@Znth Z) (1) (c2) (0)))
.

Definition maximum_matches_entail_wit_2_4_split_goal_4 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : (i <> end2)) (PreH2 : (i <> end1)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= end1)) (PreH9 : (end1 <= n)) (PreH10 : (i <= end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (0 <= ((@Znth Z) (0) (c2) (0)))
.

Definition maximum_matches_entail_wit_2_4_split_goal_5 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : (i <> end2)) (PreH2 : (i <> end1)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= end1)) (PreH9 : (end1 <= n)) (PreH10 : (i <= end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (0 <= ((@Znth Z) (1) (c1) (0)))
.

Definition maximum_matches_entail_wit_2_4_split_goal_6 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : (i <> end2)) (PreH2 : (i <> end1)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= end1)) (PreH9 : (end1 <= n)) (PreH10 : (i <= end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (0 <= ((@Znth Z) (0) (c1) (0)))
.

Definition maximum_matches_entail_wit_3_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c1 0) = 0)) (PreH2 : ((Znth 0 c2 0) = 0)) (PreH3 : ((Znth 0 c1 0) <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 1 c1 0) = 0) ”
  &&  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_entail_wit_3_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c1 0) = 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
|--
  (“ ((Znth 1 c1 0) = 0) ”
  &&  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q ))
  ||
  (“ ((Znth 1 c2 0) = 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q ))
.

Definition maximum_matches_entail_wit_3_3 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) = 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 1 c2 0) = 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_entail_wit_3_4 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) = 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  (“ ((Znth 1 c1 0) = 0) ”
  &&  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q ))
  ||
  (“ ((Znth 1 c2 0) = 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q ))
.

Definition maximum_matches_entail_wit_4_1 :=
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  EX (c1_2: (@list Z))  (c2_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) <= end1) ”
  &&  “ (end1 <= n) ”
  &&  “ ((i + 1 ) <= end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= (answer + 1 )) ”
  &&  “ ((answer + 1 ) <= (i + 1 )) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1_2)) = 2) ”
  &&  “ (((@Zlength Z) (c2_2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p (i + 1 ) end1 c1_2 ) ”
  &&  “ (edit_stock q (i + 1 ) end2 c2_2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (edit_frontier u v p q (i + 1 ) end1 end2 c1_2 c2_2 (answer + 1 ) ) ”
  &&  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count1" ) ) 2 c1_2 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2_2 )
) \/
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  TT && emp 
|--
  “ (edit_frontier u v p q (i + 1 ) end1 end2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) (answer + 1 ) ) ”
  &&  “ (edit_stock q (i + 1 ) end2 ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) ) ”
  &&  “ (edit_stock p (i + 1 ) end1 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)))) = 2) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)))) = 2) ”
  &&  emp
).

Definition maximum_matches_entail_wit_4_1_split_goal_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_frontier u v p q (i + 1 ) end1 end2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) (answer + 1 ) )
.

Definition maximum_matches_entail_wit_4_1_split_goal_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_stock q (i + 1 ) end2 ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) )
.

Definition maximum_matches_entail_wit_4_1_split_goal_3 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_stock p (i + 1 ) end1 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
.

Definition maximum_matches_entail_wit_4_1_split_goal_4 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (((@Zlength Z) (((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)))) = 2)
.

Definition maximum_matches_entail_wit_4_1_split_goal_5 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (((@Zlength Z) (((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)))) = 2)
.

Definition maximum_matches_entail_wit_4_2 :=
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  EX (c1_2: (@list Z))  (c2_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) <= end1) ”
  &&  “ (end1 <= n) ”
  &&  “ ((i + 1 ) <= end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= (answer + 1 )) ”
  &&  “ ((answer + 1 ) <= (i + 1 )) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1_2)) = 2) ”
  &&  “ (((@Zlength Z) (c2_2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p (i + 1 ) end1 c1_2 ) ”
  &&  “ (edit_stock q (i + 1 ) end2 c2_2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (edit_frontier u v p q (i + 1 ) end1 end2 c1_2 c2_2 (answer + 1 ) ) ”
  &&  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count1" ) ) 2 c1_2 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2_2 )
) \/
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  TT && emp 
|--
  “ (edit_frontier u v p q (i + 1 ) end1 end2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) (answer + 1 ) ) ”
  &&  “ (edit_stock q (i + 1 ) end2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) ) ”
  &&  “ (edit_stock p (i + 1 ) end1 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)))) = 2) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)))) = 2) ”
  &&  emp
).

Definition maximum_matches_entail_wit_4_2_split_goal_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_frontier u v p q (i + 1 ) end1 end2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) (answer + 1 ) )
.

Definition maximum_matches_entail_wit_4_2_split_goal_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_stock q (i + 1 ) end2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) )
.

Definition maximum_matches_entail_wit_4_2_split_goal_3 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_stock p (i + 1 ) end1 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
.

Definition maximum_matches_entail_wit_4_2_split_goal_4 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (((@Zlength Z) (((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)))) = 2)
.

Definition maximum_matches_entail_wit_4_2_split_goal_5 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (((@Zlength Z) (((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)))) = 2)
.

Definition maximum_matches_entail_wit_4_3 :=
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  EX (c1_2: (@list Z))  (c2_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) <= end1) ”
  &&  “ (end1 <= n) ”
  &&  “ ((i + 1 ) <= end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= (answer + 1 )) ”
  &&  “ ((answer + 1 ) <= (i + 1 )) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1_2)) = 2) ”
  &&  “ (((@Zlength Z) (c2_2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p (i + 1 ) end1 c1_2 ) ”
  &&  “ (edit_stock q (i + 1 ) end2 c2_2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (edit_frontier u v p q (i + 1 ) end1 end2 c1_2 c2_2 (answer + 1 ) ) ”
  &&  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count1" ) ) 2 c1_2 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2_2 )
) \/
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  TT && emp 
|--
  “ (edit_frontier u v p q (i + 1 ) end1 end2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) (answer + 1 ) ) ”
  &&  “ (edit_stock q (i + 1 ) end2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) ) ”
  &&  “ (edit_stock p (i + 1 ) end1 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)))) = 2) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)))) = 2) ”
  &&  emp
).

Definition maximum_matches_entail_wit_4_3_split_goal_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_frontier u v p q (i + 1 ) end1 end2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) (answer + 1 ) )
.

Definition maximum_matches_entail_wit_4_3_split_goal_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_stock q (i + 1 ) end2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) )
.

Definition maximum_matches_entail_wit_4_3_split_goal_3 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_stock p (i + 1 ) end1 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
.

Definition maximum_matches_entail_wit_4_3_split_goal_4 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (((@Zlength Z) (((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)))) = 2)
.

Definition maximum_matches_entail_wit_4_3_split_goal_5 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (((@Zlength Z) (((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)))) = 2)
.

Definition maximum_matches_entail_wit_4_4 :=
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  EX (c1_2: (@list Z))  (c2_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) <= end1) ”
  &&  “ (end1 <= n) ”
  &&  “ ((i + 1 ) <= end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= (answer + 0 )) ”
  &&  “ ((answer + 0 ) <= (i + 1 )) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1_2)) = 2) ”
  &&  “ (((@Zlength Z) (c2_2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p (i + 1 ) end1 c1_2 ) ”
  &&  “ (edit_stock q (i + 1 ) end2 c2_2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (edit_frontier u v p q (i + 1 ) end1 end2 c1_2 c2_2 (answer + 0 ) ) ”
  &&  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count1" ) ) 2 c1_2 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2_2 )
) \/
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  TT && emp 
|--
  “ (edit_frontier u v p q (i + 1 ) end1 end2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) (answer + 0 ) ) ”
  &&  “ (edit_stock q (i + 1 ) end2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) ) ”
  &&  “ (edit_stock p (i + 1 ) end1 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)))) = 2) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)))) = 2) ”
  &&  emp
).

Definition maximum_matches_entail_wit_4_4_split_goal_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_frontier u v p q (i + 1 ) end1 end2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) (answer + 0 ) )
.

Definition maximum_matches_entail_wit_4_4_split_goal_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_stock q (i + 1 ) end2 ((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)) )
.

Definition maximum_matches_entail_wit_4_4_split_goal_3 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_stock p (i + 1 ) end1 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
.

Definition maximum_matches_entail_wit_4_4_split_goal_4 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (((@Zlength Z) (((@replace_Znth Z) (1) (((Znth 1 c2 0) - 1 )) (c2)))) = 2)
.

Definition maximum_matches_entail_wit_4_4_split_goal_5 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (((@Zlength Z) (((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)))) = 2)
.

Definition maximum_matches_entail_wit_4_5 :=
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  EX (c1_2: (@list Z))  (c2_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) <= end1) ”
  &&  “ (end1 <= n) ”
  &&  “ ((i + 1 ) <= end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= (answer + 0 )) ”
  &&  “ ((answer + 0 ) <= (i + 1 )) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1_2)) = 2) ”
  &&  “ (((@Zlength Z) (c2_2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p (i + 1 ) end1 c1_2 ) ”
  &&  “ (edit_stock q (i + 1 ) end2 c2_2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (edit_frontier u v p q (i + 1 ) end1 end2 c1_2 c2_2 (answer + 0 ) ) ”
  &&  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count1" ) ) 2 c1_2 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2_2 )
) \/
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  TT && emp 
|--
  “ (edit_frontier u v p q (i + 1 ) end1 end2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) (answer + 0 ) ) ”
  &&  “ (edit_stock q (i + 1 ) end2 ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) ) ”
  &&  “ (edit_stock p (i + 1 ) end1 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)))) = 2) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)))) = 2) ”
  &&  emp
).

Definition maximum_matches_entail_wit_4_5_split_goal_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_frontier u v p q (i + 1 ) end1 end2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) (answer + 0 ) )
.

Definition maximum_matches_entail_wit_4_5_split_goal_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_stock q (i + 1 ) end2 ((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)) )
.

Definition maximum_matches_entail_wit_4_5_split_goal_3 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_stock p (i + 1 ) end1 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
.

Definition maximum_matches_entail_wit_4_5_split_goal_4 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (((@Zlength Z) (((@replace_Znth Z) (0) (((Znth 0 c2 0) - 1 )) (c2)))) = 2)
.

Definition maximum_matches_entail_wit_4_5_split_goal_5 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (((@Zlength Z) (((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)))) = 2)
.

Definition maximum_matches_return_wit_1 :=
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (i <= end1)) (PreH7 : (end1 <= n)) (PreH8 : (i <= end2)) (PreH9 : (end2 <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((@Zlength Z) (u)) = n)) (PreH13 : (((@Zlength Z) (v)) = n)) (PreH14 : (((@Zlength Z) (p)) = n)) (PreH15 : (((@Zlength Z) (q)) = n)) (PreH16 : (((@Zlength Z) (c1)) = 2)) (PreH17 : (((@Zlength Z) (c2)) = 2)) (PreH18 : (edit_binary_pair u p n )) (PreH19 : (edit_binary_pair v q n )) (PreH20 : (edit_stock p i end1 c1 )) (PreH21 : (edit_stock q i end2 c2 )) (PreH22 : (edit_boundary p end1 )) (PreH23 : (edit_boundary q end2 )) (PreH24 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (edit_spec u v p q answer ) ”
  &&  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
) \/
(
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (i <= end1)) (PreH7 : (end1 <= n)) (PreH8 : (i <= end2)) (PreH9 : (end2 <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((@Zlength Z) (u)) = n)) (PreH13 : (((@Zlength Z) (v)) = n)) (PreH14 : (((@Zlength Z) (p)) = n)) (PreH15 : (((@Zlength Z) (q)) = n)) (PreH16 : (((@Zlength Z) (c1)) = 2)) (PreH17 : (((@Zlength Z) (c2)) = 2)) (PreH18 : (edit_binary_pair u p n )) (PreH19 : (edit_binary_pair v q n )) (PreH20 : (edit_stock p i end1 c1 )) (PreH21 : (edit_stock q i end2 c2 )) (PreH22 : (edit_boundary p end1 )) (PreH23 : (edit_boundary q end2 )) (PreH24 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  TT && emp 
|--
  “ (edit_spec u v p q answer ) ”
  &&  emp
).

Definition maximum_matches_return_wit_1_split_goal_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (i <= end1)) (PreH7 : (end1 <= n)) (PreH8 : (i <= end2)) (PreH9 : (end2 <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((@Zlength Z) (u)) = n)) (PreH13 : (((@Zlength Z) (v)) = n)) (PreH14 : (((@Zlength Z) (p)) = n)) (PreH15 : (((@Zlength Z) (q)) = n)) (PreH16 : (((@Zlength Z) (c1)) = 2)) (PreH17 : (((@Zlength Z) (c2)) = 2)) (PreH18 : (edit_binary_pair u p n )) (PreH19 : (edit_binary_pair v q n )) (PreH20 : (edit_stock p i end1 c1 )) (PreH21 : (edit_stock q i end2 c2 )) (PreH22 : (edit_boundary p end1 )) (PreH23 : (edit_boundary q end2 )) (PreH24 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (edit_spec u v p q answer )
.

Definition maximum_matches_partial_solve_wit_1 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  (IntArray.undef_full ( &( "count2" ) ) 2 )
  **  (IntArray.undef_full ( &( "count1" ) ) 2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "count1" ) ) 1 2 )
  **  (IntArray.undef_full ( &( "count2" ) ) 2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_2 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "count1" ) ) 1 2 )
  **  (IntArray.undef_full ( &( "count2" ) ) 2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |->_)
  **  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "count2" ) ) 2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_3 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "count2" ) ) 2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  (((( &( "count2" ) ) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "count2" ) ) 1 2 )
  **  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_4 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (u)) = n)) (PreH4 : (((@Zlength Z) (v)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (q)) = n)) (PreH7 : (edit_binary_pair u p n )) (PreH8 : (edit_binary_pair v q n )),
  (((( &( "count2" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "count2" ) ) 1 2 )
  **  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  (((( &( "count2" ) ) + (1 * sizeof(INT)))) # Int  |->_)
  **  (((( &( "count2" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> 0)
  **  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_5 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : (i = end1)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (i <= end1)) (PreH8 : (end1 <= n)) (PreH9 : (i <= end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_boundary p i ) ”
  &&  “ (i = end1) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (i <= end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i <= end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (CharArray.full s1 n u )
  **  (CharArray.full t1 n p )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
.

Definition maximum_matches_partial_solve_wit_6 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z) (e: Z) (c: (@list Z))  (PreH1 : (i = end2)) (PreH2 : (i < e)) (PreH3 : (e <= n)) (PreH4 : (((@Zlength Z) (u)) = n)) (PreH5 : (((@Zlength Z) (p)) = n)) (PreH6 : (((@Zlength Z) (c)) = 2)) (PreH7 : (edit_block p i e )) (PreH8 : (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (48)))) (PreH9 : (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (49)))) (PreH10 : (0 <= ((@Znth Z) (0) (c) (0)))) (PreH11 : (0 <= ((@Znth Z) (1) (c) (0)))) (PreH12 : ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i ))) (PreH13 : (edit_boundary p e )) (PreH14 : (i = end1)) (PreH15 : (i < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (i <= end1)) (PreH21 : (end1 <= n)) (PreH22 : (i <= end2)) (PreH23 : (end2 <= n)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= i)) (PreH26 : (((@Zlength Z) (u)) = n)) (PreH27 : (((@Zlength Z) (v)) = n)) (PreH28 : (((@Zlength Z) (p)) = n)) (PreH29 : (((@Zlength Z) (q)) = n)) (PreH30 : (((@Zlength Z) (c1)) = 2)) (PreH31 : (((@Zlength Z) (c2)) = 2)) (PreH32 : (edit_binary_pair u p n )) (PreH33 : (edit_binary_pair v q n )) (PreH34 : (edit_stock p i end1 c1 )) (PreH35 : (edit_stock q i end2 c2 )) (PreH36 : (edit_boundary p end1 )) (PreH37 : (edit_boundary q end2 )) (PreH38 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (CharArray.full s1 n u )
  **  (CharArray.full t1 n p )
  **  (IntArray.full ( &( "count1" ) ) 2 c )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_boundary q i ) ”
  &&  “ (i = end2) ”
  &&  “ (i < e) ”
  &&  “ (e <= n) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (c)) = 2) ”
  &&  “ (edit_block p i e ) ”
  &&  “ (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (48))) ”
  &&  “ (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (i) (e) (u))) (49))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c) (0))) ”
  &&  “ ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - i )) ”
  &&  “ (edit_boundary p e ) ”
  &&  “ (i = end1) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (i <= end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i <= end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (CharArray.full s2 n v )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full t1 n p )
  **  (IntArray.full ( &( "count1" ) ) 2 c )
.

Definition maximum_matches_partial_solve_wit_7 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : (i = end2)) (PreH2 : (i <> end1)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= end1)) (PreH9 : (end1 <= n)) (PreH10 : (i <= end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_boundary q i ) ”
  &&  “ (i = end2) ”
  &&  “ (i <> end1) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (i <= end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i <= end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (CharArray.full s2 n v )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full t1 n p )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
.

Definition maximum_matches_partial_solve_wit_8 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (i < end1)) (PreH6 : (end1 <= n)) (PreH7 : (i < end2)) (PreH8 : (end2 <= n)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= i)) (PreH11 : (((@Zlength Z) (u)) = n)) (PreH12 : (((@Zlength Z) (v)) = n)) (PreH13 : (((@Zlength Z) (p)) = n)) (PreH14 : (((@Zlength Z) (q)) = n)) (PreH15 : (((@Zlength Z) (c1)) = 2)) (PreH16 : (((@Zlength Z) (c2)) = 2)) (PreH17 : (edit_binary_pair u p n )) (PreH18 : (edit_binary_pair v q n )) (PreH19 : (edit_stock p i end1 c1 )) (PreH20 : (edit_stock q i end2 c2 )) (PreH21 : (edit_boundary p end1 )) (PreH22 : (edit_boundary q end2 )) (PreH23 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH24 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH25 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH27 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH28 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH29 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 c1 0))
  **  (IntArray.missing_i ( &( "count1" ) ) 0 0 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
.

Definition maximum_matches_partial_solve_wit_9 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c1 0) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (i < end1)) (PreH7 : (end1 <= n)) (PreH8 : (i < end2)) (PreH9 : (end2 <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((@Zlength Z) (u)) = n)) (PreH13 : (((@Zlength Z) (v)) = n)) (PreH14 : (((@Zlength Z) (p)) = n)) (PreH15 : (((@Zlength Z) (q)) = n)) (PreH16 : (((@Zlength Z) (c1)) = 2)) (PreH17 : (((@Zlength Z) (c2)) = 2)) (PreH18 : (edit_binary_pair u p n )) (PreH19 : (edit_binary_pair v q n )) (PreH20 : (edit_stock p i end1 c1 )) (PreH21 : (edit_stock q i end2 c2 )) (PreH22 : (edit_boundary p end1 )) (PreH23 : (edit_boundary q end2 )) (PreH24 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH25 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH28 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH29 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH30 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
|--
  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count2" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 c2 0))
  **  (IntArray.missing_i ( &( "count2" ) ) 0 0 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_10 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c1 0) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (i < end1)) (PreH7 : (end1 <= n)) (PreH8 : (i < end2)) (PreH9 : (end2 <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((@Zlength Z) (u)) = n)) (PreH13 : (((@Zlength Z) (v)) = n)) (PreH14 : (((@Zlength Z) (p)) = n)) (PreH15 : (((@Zlength Z) (q)) = n)) (PreH16 : (((@Zlength Z) (c1)) = 2)) (PreH17 : (((@Zlength Z) (c2)) = 2)) (PreH18 : (edit_binary_pair u p n )) (PreH19 : (edit_binary_pair v q n )) (PreH20 : (edit_stock p i end1 c1 )) (PreH21 : (edit_stock q i end2 c2 )) (PreH22 : (edit_boundary p end1 )) (PreH23 : (edit_boundary q end2 )) (PreH24 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH25 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH28 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH29 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH30 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
|--
  “ ((Znth 0 c1 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> (Znth 1 c1 0))
  **  (IntArray.missing_i ( &( "count1" ) ) 1 0 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
.

Definition maximum_matches_partial_solve_wit_11 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> (Znth 1 c1 0))
  **  (IntArray.missing_i ( &( "count1" ) ) 1 0 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_12 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c1 0) <> 0)) (PreH2 : ((Znth 0 c2 0) = 0)) (PreH3 : ((Znth 0 c1 0) <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count2" ) ) + (1 * sizeof(INT)))) # Int  |-> (Znth 1 c2 0))
  **  (IntArray.missing_i ( &( "count2" ) ) 1 0 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_13 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c1 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
|--
  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count2" ) ) + (1 * sizeof(INT)))) # Int  |-> (Znth 1 c2 0))
  **  (IntArray.missing_i ( &( "count2" ) ) 1 0 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_14 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c1 0) = 0)) (PreH2 : ((Znth 0 c2 0) = 0)) (PreH3 : ((Znth 0 c1 0) <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 1 c1 0) = 0) ”
  &&  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 c1 0))
  **  (IntArray.missing_i ( &( "count1" ) ) 0 0 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_15 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) = 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 1 c2 0) = 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 c1 0))
  **  (IntArray.missing_i ( &( "count1" ) ) 0 0 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_16 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c1 0) <> 0)) (PreH2 : ((Znth 1 c1 0) = 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ ((Znth 1 c1 0) = 0) ”
  &&  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count2" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 c2 0))
  **  (IntArray.missing_i ( &( "count2" ) ) 0 0 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_17 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c1 0) = 0)) (PreH2 : ((Znth 1 c2 0) = 0)) (PreH3 : ((Znth 1 c1 0) <> 0)) (PreH4 : ((Znth 0 c1 0) = 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 0 c1 0) = 0) ”
  &&  “ ((Znth 1 c2 0) = 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count2" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 c2 0))
  **  (IntArray.missing_i ( &( "count2" ) ) 0 0 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_18 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 0 c2 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 c1 0))
  **  (IntArray.missing_i ( &( "count1" ) ) 0 0 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_19 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 0 c2 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "count1" ) ) 0 0 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_20 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 1 c2 0) <> 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> (Znth 1 c1 0))
  **  (IntArray.missing_i ( &( "count1" ) ) 1 0 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_21 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 1 c2 0) <> 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "count1" ) ) 1 0 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_22 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 1 c2 0) <> 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> (Znth 1 c1 0))
  **  (IntArray.missing_i ( &( "count1" ) ) 1 0 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_23 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 1 c2 0) <> 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "count1" ) ) 1 0 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_24 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ ((Znth 1 c1 0) = 0) ”
  &&  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 c1 0))
  **  (IntArray.missing_i ( &( "count1" ) ) 0 0 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_25 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ ((Znth 1 c1 0) = 0) ”
  &&  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count1" ) ) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "count1" ) ) 0 0 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_26 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 0 c2 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ ((Znth 1 c2 0) = 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |-> (Znth 1 c1 0))
  **  (IntArray.missing_i ( &( "count1" ) ) 1 0 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_27 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 0 c2 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ ((Znth 1 c2 0) = 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count1" ) ) + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "count1" ) ) 1 0 2 c1 )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_28 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 0 c2 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count2" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 c2 0))
  **  (IntArray.missing_i ( &( "count2" ) ) 0 0 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_29 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (i < end1)) (PreH8 : (end1 <= n)) (PreH9 : (i < end2)) (PreH10 : (end2 <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((@Zlength Z) (u)) = n)) (PreH14 : (((@Zlength Z) (v)) = n)) (PreH15 : (((@Zlength Z) (p)) = n)) (PreH16 : (((@Zlength Z) (q)) = n)) (PreH17 : (((@Zlength Z) (c1)) = 2)) (PreH18 : (((@Zlength Z) (c2)) = 2)) (PreH19 : (edit_binary_pair u p n )) (PreH20 : (edit_binary_pair v q n )) (PreH21 : (edit_stock p i end1 c1 )) (PreH22 : (edit_stock q i end2 c2 )) (PreH23 : (edit_boundary p end1 )) (PreH24 : (edit_boundary q end2 )) (PreH25 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH26 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH29 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH30 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH31 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 0 c2 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count2" ) ) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "count2" ) ) 0 0 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_30 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 1 c2 0) <> 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count2" ) ) + (1 * sizeof(INT)))) # Int  |-> (Znth 1 c2 0))
  **  (IntArray.missing_i ( &( "count2" ) ) 1 0 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_31 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c1 0) = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i < end1)) (PreH9 : (end1 <= n)) (PreH10 : (i < end2)) (PreH11 : (end2 <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((@Zlength Z) (u)) = n)) (PreH15 : (((@Zlength Z) (v)) = n)) (PreH16 : (((@Zlength Z) (p)) = n)) (PreH17 : (((@Zlength Z) (q)) = n)) (PreH18 : (((@Zlength Z) (c1)) = 2)) (PreH19 : (((@Zlength Z) (c2)) = 2)) (PreH20 : (edit_binary_pair u p n )) (PreH21 : (edit_binary_pair v q n )) (PreH22 : (edit_stock p i end1 c1 )) (PreH23 : (edit_stock q i end2 c2 )) (PreH24 : (edit_boundary p end1 )) (PreH25 : (edit_boundary q end2 )) (PreH26 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH27 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH30 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH31 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH32 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 1 c2 0) <> 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count2" ) ) + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "count2" ) ) 1 0 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_32 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 1 c2 0) <> 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count2" ) ) + (1 * sizeof(INT)))) # Int  |-> (Znth 1 c2 0))
  **  (IntArray.missing_i ( &( "count2" ) ) 1 0 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_33 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 1 c2 0) <> 0)) (PreH2 : ((Znth 1 c1 0) <> 0)) (PreH3 : ((Znth 0 c2 0) = 0)) (PreH4 : ((Znth 0 c1 0) <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i < end1)) (PreH10 : (end1 <= n)) (PreH11 : (i < end2)) (PreH12 : (end2 <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((@Zlength Z) (u)) = n)) (PreH16 : (((@Zlength Z) (v)) = n)) (PreH17 : (((@Zlength Z) (p)) = n)) (PreH18 : (((@Zlength Z) (q)) = n)) (PreH19 : (((@Zlength Z) (c1)) = 2)) (PreH20 : (((@Zlength Z) (c2)) = 2)) (PreH21 : (edit_binary_pair u p n )) (PreH22 : (edit_binary_pair v q n )) (PreH23 : (edit_stock p i end1 c1 )) (PreH24 : (edit_stock q i end2 c2 )) (PreH25 : (edit_boundary p end1 )) (PreH26 : (edit_boundary q end2 )) (PreH27 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH28 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH30 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH31 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH32 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH33 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 1 c2 0) <> 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count2" ) ) + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "count2" ) ) 1 0 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_34 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ ((Znth 1 c1 0) = 0) ”
  &&  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count2" ) ) + (1 * sizeof(INT)))) # Int  |-> (Znth 1 c2 0))
  **  (IntArray.missing_i ( &( "count2" ) ) 1 0 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_35 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) = 0)) (PreH2 : ((Znth 0 c1 0) <> 0)) (PreH3 : ((Znth 1 c1 0) = 0)) (PreH4 : ((Znth 0 c2 0) = 0)) (PreH5 : ((Znth 0 c1 0) <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ ((Znth 1 c1 0) = 0) ”
  &&  “ ((Znth 0 c2 0) = 0) ”
  &&  “ ((Znth 0 c1 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count2" ) ) + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "count2" ) ) 1 0 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (0) (((Znth 0 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_36 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 0 c2 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ ((Znth 1 c2 0) = 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count2" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 c2 0))
  **  (IntArray.missing_i ( &( "count2" ) ) 0 0 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Definition maximum_matches_partial_solve_wit_37 :=
forall (u: (@list Z)) (v: (@list Z)) (p: (@list Z)) (q: (@list Z)) (n: Z) (s1: Z) (s2: Z) (t1: Z) (t2: Z) (c1: (@list Z)) (c2: (@list Z)) (i: Z) (end1: Z) (end2: Z) (answer: Z)  (PreH1 : ((Znth 0 c2 0) <> 0)) (PreH2 : ((Znth 0 c1 0) = 0)) (PreH3 : ((Znth 1 c2 0) = 0)) (PreH4 : ((Znth 1 c1 0) <> 0)) (PreH5 : ((Znth 0 c1 0) = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i < end1)) (PreH11 : (end1 <= n)) (PreH12 : (i < end2)) (PreH13 : (end2 <= n)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= i)) (PreH16 : (((@Zlength Z) (u)) = n)) (PreH17 : (((@Zlength Z) (v)) = n)) (PreH18 : (((@Zlength Z) (p)) = n)) (PreH19 : (((@Zlength Z) (q)) = n)) (PreH20 : (((@Zlength Z) (c1)) = 2)) (PreH21 : (((@Zlength Z) (c2)) = 2)) (PreH22 : (edit_binary_pair u p n )) (PreH23 : (edit_binary_pair v q n )) (PreH24 : (edit_stock p i end1 c1 )) (PreH25 : (edit_stock q i end2 c2 )) (PreH26 : (edit_boundary p end1 )) (PreH27 : (edit_boundary q end2 )) (PreH28 : (0 <= ((@Znth Z) (0) (c1) (0)))) (PreH29 : (0 <= ((@Znth Z) (1) (c1) (0)))) (PreH30 : (0 <= ((@Znth Z) (0) (c2) (0)))) (PreH31 : (0 <= ((@Znth Z) (1) (c2) (0)))) (PreH32 : ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i ))) (PreH33 : ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i ))) (PreH34 : (edit_frontier u v p q i end1 end2 c1 c2 answer )),
  (IntArray.full ( &( "count2" ) ) 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
|--
  “ ((Znth 0 c2 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ ((Znth 1 c2 0) = 0) ”
  &&  “ ((Znth 1 c1 0) <> 0) ”
  &&  “ ((Znth 0 c1 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < end1) ”
  &&  “ (end1 <= n) ”
  &&  “ (i < end2) ”
  &&  “ (end2 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (((@Zlength Z) (c1)) = 2) ”
  &&  “ (((@Zlength Z) (c2)) = 2) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  “ (edit_stock p i end1 c1 ) ”
  &&  “ (edit_stock q i end2 c2 ) ”
  &&  “ (edit_boundary p end1 ) ”
  &&  “ (edit_boundary q end2 ) ”
  &&  “ (0 <= ((@Znth Z) (0) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c2) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c2) (0))) ”
  &&  “ ((((@Znth Z) (0) (c1) (0)) + ((@Znth Z) (1) (c1) (0)) ) = (end1 - i )) ”
  &&  “ ((((@Znth Z) (0) (c2) (0)) + ((@Znth Z) (1) (c2) (0)) ) = (end2 - i )) ”
  &&  “ (edit_frontier u v p q i end1 end2 c1 c2 answer ) ”
  &&  (((( &( "count2" ) ) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "count2" ) ) 0 0 2 c2 )
  **  (IntArray.full ( &( "count1" ) ) 2 ((@replace_Znth Z) (1) (((Znth 1 c1 0) - 1 )) (c1)) )
  **  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )
.

Module Type VC_Correct.

Include common_Strategy_Correct.
Include char_array_Strategy_Correct.
Include int_array_Strategy_Correct.

Axiom proof_of_read_block_safety_wit_1 : read_block_safety_wit_1.
Axiom proof_of_read_block_safety_wit_2 : read_block_safety_wit_2.
Axiom proof_of_read_block_safety_wit_3 : read_block_safety_wit_3.
Axiom proof_of_read_block_safety_wit_4 : read_block_safety_wit_4.
Axiom proof_of_read_block_safety_wit_5 : read_block_safety_wit_5.
Axiom proof_of_read_block_safety_wit_6 : read_block_safety_wit_6.
Axiom proof_of_read_block_safety_wit_7 : read_block_safety_wit_7.
Axiom proof_of_read_block_safety_wit_8 : read_block_safety_wit_8.
Axiom proof_of_read_block_safety_wit_9 : read_block_safety_wit_9.
Axiom proof_of_read_block_safety_wit_10 : read_block_safety_wit_10.
Axiom proof_of_read_block_safety_wit_11 : read_block_safety_wit_11.
Axiom proof_of_read_block_safety_wit_12 : read_block_safety_wit_12.
Axiom proof_of_read_block_safety_wit_13 : read_block_safety_wit_13.
Axiom proof_of_read_block_safety_wit_14 : read_block_safety_wit_14.
Axiom proof_of_read_block_safety_wit_15 : read_block_safety_wit_15.
Axiom proof_of_read_block_safety_wit_16 : read_block_safety_wit_16.
Axiom proof_of_read_block_safety_wit_17 : read_block_safety_wit_17.
Axiom proof_of_read_block_safety_wit_18 : read_block_safety_wit_18.
Axiom proof_of_read_block_safety_wit_19 : read_block_safety_wit_19.
Axiom proof_of_read_block_safety_wit_20 : read_block_safety_wit_20.
Axiom proof_of_read_block_safety_wit_21 : read_block_safety_wit_21.
Axiom proof_of_read_block_safety_wit_22 : read_block_safety_wit_22.
Axiom proof_of_read_block_safety_wit_23 : read_block_safety_wit_23.
Axiom proof_of_read_block_safety_wit_24 : read_block_safety_wit_24.
Axiom proof_of_read_block_safety_wit_25 : read_block_safety_wit_25.
Axiom proof_of_read_block_safety_wit_26 : read_block_safety_wit_26.
Axiom proof_of_read_block_entail_wit_1 : read_block_entail_wit_1.
Axiom proof_of_read_block_entail_wit_2 : read_block_entail_wit_2.
Axiom proof_of_read_block_entail_wit_3_1 : read_block_entail_wit_3_1.
Axiom proof_of_read_block_entail_wit_3_2 : read_block_entail_wit_3_2.
Axiom proof_of_read_block_entail_wit_3_3 : read_block_entail_wit_3_3.
Axiom proof_of_read_block_entail_wit_4 : read_block_entail_wit_4.
Axiom proof_of_read_block_entail_wit_5 : read_block_entail_wit_5.
Axiom proof_of_read_block_return_wit_1 : read_block_return_wit_1.
Axiom proof_of_read_block_partial_solve_wit_1 : read_block_partial_solve_wit_1.
Axiom proof_of_read_block_partial_solve_wit_2 : read_block_partial_solve_wit_2.
Axiom proof_of_read_block_partial_solve_wit_3 : read_block_partial_solve_wit_3.
Axiom proof_of_read_block_partial_solve_wit_4 : read_block_partial_solve_wit_4.
Axiom proof_of_read_block_partial_solve_wit_5 : read_block_partial_solve_wit_5.
Axiom proof_of_read_block_partial_solve_wit_6 : read_block_partial_solve_wit_6.
Axiom proof_of_read_block_partial_solve_wit_7 : read_block_partial_solve_wit_7.
Axiom proof_of_read_block_partial_solve_wit_8 : read_block_partial_solve_wit_8.
Axiom proof_of_read_block_partial_solve_wit_9 : read_block_partial_solve_wit_9.
Axiom proof_of_read_block_partial_solve_wit_10 : read_block_partial_solve_wit_10.
Axiom proof_of_read_block_partial_solve_wit_11 : read_block_partial_solve_wit_11.
Axiom proof_of_read_block_partial_solve_wit_12 : read_block_partial_solve_wit_12.
Axiom proof_of_maximum_matches_safety_wit_1 : maximum_matches_safety_wit_1.
Axiom proof_of_maximum_matches_safety_wit_2 : maximum_matches_safety_wit_2.
Axiom proof_of_maximum_matches_safety_wit_3 : maximum_matches_safety_wit_3.
Axiom proof_of_maximum_matches_safety_wit_4 : maximum_matches_safety_wit_4.
Axiom proof_of_maximum_matches_safety_wit_5 : maximum_matches_safety_wit_5.
Axiom proof_of_maximum_matches_safety_wit_6 : maximum_matches_safety_wit_6.
Axiom proof_of_maximum_matches_safety_wit_7 : maximum_matches_safety_wit_7.
Axiom proof_of_maximum_matches_safety_wit_8 : maximum_matches_safety_wit_8.
Axiom proof_of_maximum_matches_safety_wit_9 : maximum_matches_safety_wit_9.
Axiom proof_of_maximum_matches_safety_wit_10 : maximum_matches_safety_wit_10.
Axiom proof_of_maximum_matches_safety_wit_11 : maximum_matches_safety_wit_11.
Axiom proof_of_maximum_matches_safety_wit_12 : maximum_matches_safety_wit_12.
Axiom proof_of_maximum_matches_safety_wit_13 : maximum_matches_safety_wit_13.
Axiom proof_of_maximum_matches_safety_wit_14 : maximum_matches_safety_wit_14.
Axiom proof_of_maximum_matches_safety_wit_15 : maximum_matches_safety_wit_15.
Axiom proof_of_maximum_matches_safety_wit_16 : maximum_matches_safety_wit_16.
Axiom proof_of_maximum_matches_safety_wit_17 : maximum_matches_safety_wit_17.
Axiom proof_of_maximum_matches_safety_wit_18 : maximum_matches_safety_wit_18.
Axiom proof_of_maximum_matches_safety_wit_19 : maximum_matches_safety_wit_19.
Axiom proof_of_maximum_matches_safety_wit_20 : maximum_matches_safety_wit_20.
Axiom proof_of_maximum_matches_safety_wit_21 : maximum_matches_safety_wit_21.
Axiom proof_of_maximum_matches_safety_wit_22 : maximum_matches_safety_wit_22.
Axiom proof_of_maximum_matches_safety_wit_23 : maximum_matches_safety_wit_23.
Axiom proof_of_maximum_matches_safety_wit_24 : maximum_matches_safety_wit_24.
Axiom proof_of_maximum_matches_safety_wit_25 : maximum_matches_safety_wit_25.
Axiom proof_of_maximum_matches_safety_wit_26 : maximum_matches_safety_wit_26.
Axiom proof_of_maximum_matches_safety_wit_27 : maximum_matches_safety_wit_27.
Axiom proof_of_maximum_matches_safety_wit_28 : maximum_matches_safety_wit_28.
Axiom proof_of_maximum_matches_safety_wit_29 : maximum_matches_safety_wit_29.
Axiom proof_of_maximum_matches_safety_wit_30 : maximum_matches_safety_wit_30.
Axiom proof_of_maximum_matches_safety_wit_31 : maximum_matches_safety_wit_31.
Axiom proof_of_maximum_matches_safety_wit_32 : maximum_matches_safety_wit_32.
Axiom proof_of_maximum_matches_safety_wit_33 : maximum_matches_safety_wit_33.
Axiom proof_of_maximum_matches_safety_wit_34 : maximum_matches_safety_wit_34.
Axiom proof_of_maximum_matches_safety_wit_35 : maximum_matches_safety_wit_35.
Axiom proof_of_maximum_matches_safety_wit_36 : maximum_matches_safety_wit_36.
Axiom proof_of_maximum_matches_safety_wit_37 : maximum_matches_safety_wit_37.
Axiom proof_of_maximum_matches_safety_wit_38 : maximum_matches_safety_wit_38.
Axiom proof_of_maximum_matches_safety_wit_39 : maximum_matches_safety_wit_39.
Axiom proof_of_maximum_matches_safety_wit_40 : maximum_matches_safety_wit_40.
Axiom proof_of_maximum_matches_safety_wit_41 : maximum_matches_safety_wit_41.
Axiom proof_of_maximum_matches_safety_wit_42 : maximum_matches_safety_wit_42.
Axiom proof_of_maximum_matches_safety_wit_43 : maximum_matches_safety_wit_43.
Axiom proof_of_maximum_matches_safety_wit_44 : maximum_matches_safety_wit_44.
Axiom proof_of_maximum_matches_safety_wit_45 : maximum_matches_safety_wit_45.
Axiom proof_of_maximum_matches_safety_wit_46 : maximum_matches_safety_wit_46.
Axiom proof_of_maximum_matches_safety_wit_47 : maximum_matches_safety_wit_47.
Axiom proof_of_maximum_matches_safety_wit_48 : maximum_matches_safety_wit_48.
Axiom proof_of_maximum_matches_safety_wit_49 : maximum_matches_safety_wit_49.
Axiom proof_of_maximum_matches_safety_wit_50 : maximum_matches_safety_wit_50.
Axiom proof_of_maximum_matches_safety_wit_51 : maximum_matches_safety_wit_51.
Axiom proof_of_maximum_matches_safety_wit_52 : maximum_matches_safety_wit_52.
Axiom proof_of_maximum_matches_safety_wit_53 : maximum_matches_safety_wit_53.
Axiom proof_of_maximum_matches_safety_wit_54 : maximum_matches_safety_wit_54.
Axiom proof_of_maximum_matches_safety_wit_55 : maximum_matches_safety_wit_55.
Axiom proof_of_maximum_matches_safety_wit_56 : maximum_matches_safety_wit_56.
Axiom proof_of_maximum_matches_safety_wit_57 : maximum_matches_safety_wit_57.
Axiom proof_of_maximum_matches_safety_wit_58 : maximum_matches_safety_wit_58.
Axiom proof_of_maximum_matches_safety_wit_59 : maximum_matches_safety_wit_59.
Axiom proof_of_maximum_matches_safety_wit_60 : maximum_matches_safety_wit_60.
Axiom proof_of_maximum_matches_safety_wit_61 : maximum_matches_safety_wit_61.
Axiom proof_of_maximum_matches_safety_wit_62 : maximum_matches_safety_wit_62.
Axiom proof_of_maximum_matches_safety_wit_63 : maximum_matches_safety_wit_63.
Axiom proof_of_maximum_matches_safety_wit_64 : maximum_matches_safety_wit_64.
Axiom proof_of_maximum_matches_safety_wit_65 : maximum_matches_safety_wit_65.
Axiom proof_of_maximum_matches_safety_wit_66 : maximum_matches_safety_wit_66.
Axiom proof_of_maximum_matches_safety_wit_67 : maximum_matches_safety_wit_67.
Axiom proof_of_maximum_matches_safety_wit_68 : maximum_matches_safety_wit_68.
Axiom proof_of_maximum_matches_safety_wit_69 : maximum_matches_safety_wit_69.
Axiom proof_of_maximum_matches_safety_wit_70 : maximum_matches_safety_wit_70.
Axiom proof_of_maximum_matches_safety_wit_71 : maximum_matches_safety_wit_71.
Axiom proof_of_maximum_matches_safety_wit_72 : maximum_matches_safety_wit_72.
Axiom proof_of_maximum_matches_safety_wit_73 : maximum_matches_safety_wit_73.
Axiom proof_of_maximum_matches_entail_wit_1 : maximum_matches_entail_wit_1.
Axiom proof_of_maximum_matches_entail_wit_2_1 : maximum_matches_entail_wit_2_1.
Axiom proof_of_maximum_matches_entail_wit_2_2 : maximum_matches_entail_wit_2_2.
Axiom proof_of_maximum_matches_entail_wit_2_3 : maximum_matches_entail_wit_2_3.
Axiom proof_of_maximum_matches_entail_wit_2_4 : maximum_matches_entail_wit_2_4.
Axiom proof_of_maximum_matches_entail_wit_3_1 : maximum_matches_entail_wit_3_1.
Axiom proof_of_maximum_matches_entail_wit_3_2 : maximum_matches_entail_wit_3_2.
Axiom proof_of_maximum_matches_entail_wit_3_3 : maximum_matches_entail_wit_3_3.
Axiom proof_of_maximum_matches_entail_wit_3_4 : maximum_matches_entail_wit_3_4.
Axiom proof_of_maximum_matches_entail_wit_4_1 : maximum_matches_entail_wit_4_1.
Axiom proof_of_maximum_matches_entail_wit_4_2 : maximum_matches_entail_wit_4_2.
Axiom proof_of_maximum_matches_entail_wit_4_3 : maximum_matches_entail_wit_4_3.
Axiom proof_of_maximum_matches_entail_wit_4_4 : maximum_matches_entail_wit_4_4.
Axiom proof_of_maximum_matches_entail_wit_4_5 : maximum_matches_entail_wit_4_5.
Axiom proof_of_maximum_matches_return_wit_1 : maximum_matches_return_wit_1.
Axiom proof_of_maximum_matches_partial_solve_wit_1 : maximum_matches_partial_solve_wit_1.
Axiom proof_of_maximum_matches_partial_solve_wit_2 : maximum_matches_partial_solve_wit_2.
Axiom proof_of_maximum_matches_partial_solve_wit_3 : maximum_matches_partial_solve_wit_3.
Axiom proof_of_maximum_matches_partial_solve_wit_4 : maximum_matches_partial_solve_wit_4.
Axiom proof_of_maximum_matches_partial_solve_wit_5 : maximum_matches_partial_solve_wit_5.
Axiom proof_of_maximum_matches_partial_solve_wit_6 : maximum_matches_partial_solve_wit_6.
Axiom proof_of_maximum_matches_partial_solve_wit_7 : maximum_matches_partial_solve_wit_7.
Axiom proof_of_maximum_matches_partial_solve_wit_8 : maximum_matches_partial_solve_wit_8.
Axiom proof_of_maximum_matches_partial_solve_wit_9 : maximum_matches_partial_solve_wit_9.
Axiom proof_of_maximum_matches_partial_solve_wit_10 : maximum_matches_partial_solve_wit_10.
Axiom proof_of_maximum_matches_partial_solve_wit_11 : maximum_matches_partial_solve_wit_11.
Axiom proof_of_maximum_matches_partial_solve_wit_12 : maximum_matches_partial_solve_wit_12.
Axiom proof_of_maximum_matches_partial_solve_wit_13 : maximum_matches_partial_solve_wit_13.
Axiom proof_of_maximum_matches_partial_solve_wit_14 : maximum_matches_partial_solve_wit_14.
Axiom proof_of_maximum_matches_partial_solve_wit_15 : maximum_matches_partial_solve_wit_15.
Axiom proof_of_maximum_matches_partial_solve_wit_16 : maximum_matches_partial_solve_wit_16.
Axiom proof_of_maximum_matches_partial_solve_wit_17 : maximum_matches_partial_solve_wit_17.
Axiom proof_of_maximum_matches_partial_solve_wit_18 : maximum_matches_partial_solve_wit_18.
Axiom proof_of_maximum_matches_partial_solve_wit_19 : maximum_matches_partial_solve_wit_19.
Axiom proof_of_maximum_matches_partial_solve_wit_20 : maximum_matches_partial_solve_wit_20.
Axiom proof_of_maximum_matches_partial_solve_wit_21 : maximum_matches_partial_solve_wit_21.
Axiom proof_of_maximum_matches_partial_solve_wit_22 : maximum_matches_partial_solve_wit_22.
Axiom proof_of_maximum_matches_partial_solve_wit_23 : maximum_matches_partial_solve_wit_23.
Axiom proof_of_maximum_matches_partial_solve_wit_24 : maximum_matches_partial_solve_wit_24.
Axiom proof_of_maximum_matches_partial_solve_wit_25 : maximum_matches_partial_solve_wit_25.
Axiom proof_of_maximum_matches_partial_solve_wit_26 : maximum_matches_partial_solve_wit_26.
Axiom proof_of_maximum_matches_partial_solve_wit_27 : maximum_matches_partial_solve_wit_27.
Axiom proof_of_maximum_matches_partial_solve_wit_28 : maximum_matches_partial_solve_wit_28.
Axiom proof_of_maximum_matches_partial_solve_wit_29 : maximum_matches_partial_solve_wit_29.
Axiom proof_of_maximum_matches_partial_solve_wit_30 : maximum_matches_partial_solve_wit_30.
Axiom proof_of_maximum_matches_partial_solve_wit_31 : maximum_matches_partial_solve_wit_31.
Axiom proof_of_maximum_matches_partial_solve_wit_32 : maximum_matches_partial_solve_wit_32.
Axiom proof_of_maximum_matches_partial_solve_wit_33 : maximum_matches_partial_solve_wit_33.
Axiom proof_of_maximum_matches_partial_solve_wit_34 : maximum_matches_partial_solve_wit_34.
Axiom proof_of_maximum_matches_partial_solve_wit_35 : maximum_matches_partial_solve_wit_35.
Axiom proof_of_maximum_matches_partial_solve_wit_36 : maximum_matches_partial_solve_wit_36.
Axiom proof_of_maximum_matches_partial_solve_wit_37 : maximum_matches_partial_solve_wit_37.

End VC_Correct.
