From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2001.P1025 Require Import p1025_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2001.P1025 Require Import p1025_c_program_spec.
Import p1025_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2001.P1025.p1025_lib.
Local Open Scope sac_scope.

(*----- Function count_partitions -----*)

Definition count_partitions_safety_wit_1 :=
forall (n: Z) (k: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 200)) (PreH3 : (0 <= k)) (PreH4 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_partitions_safety_wit_2 :=
forall (n: Z) (k: Z)  (PreH1 : (n < 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= k)) (PreH5 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ False ”
.

Definition count_partitions_safety_wit_3 :=
forall (n: Z) (k: Z)  (PreH1 : (n >= 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= k)) (PreH5 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_partitions_safety_wit_4 :=
forall (n: Z) (k: Z)  (PreH1 : (k < 0)) (PreH2 : (n >= 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= 200)) (PreH5 : (0 <= k)) (PreH6 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ False ”
.

Definition count_partitions_safety_wit_5 :=
forall (n: Z) (k: Z)  (PreH1 : (k >= 0)) (PreH2 : (n >= 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= 200)) (PreH5 : (0 <= k)) (PreH6 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_partitions_safety_wit_6 :=
forall (n: Z) (k: Z)  (PreH1 : (n = 0)) (PreH2 : (k >= 0)) (PreH3 : (n >= 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 200)) (PreH6 : (0 <= k)) (PreH7 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_partitions_safety_wit_7 :=
forall (n: Z) (k: Z)  (PreH1 : (k = 0)) (PreH2 : (n = 0)) (PreH3 : (k >= 0)) (PreH4 : (n >= 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 200)) (PreH7 : (0 <= k)) (PreH8 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_partitions_safety_wit_8 :=
forall (n: Z) (k: Z)  (PreH1 : (n <> 0)) (PreH2 : (k >= 0)) (PreH3 : (n >= 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 200)) (PreH6 : (0 <= k)) (PreH7 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_partitions_safety_wit_9 :=
forall (n: Z) (k: Z)  (PreH1 : (k <> 0)) (PreH2 : (n = 0)) (PreH3 : (k >= 0)) (PreH4 : (n >= 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 200)) (PreH7 : (0 <= k)) (PreH8 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_partitions_safety_wit_10 :=
forall (n: Z) (k: Z)  (PreH1 : (n = 0)) (PreH2 : (n <> 0)) (PreH3 : (k >= 0)) (PreH4 : (n >= 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 200)) (PreH7 : (0 <= k)) (PreH8 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ False ”
.

Definition count_partitions_safety_wit_11 :=
forall (n: Z) (k: Z)  (PreH1 : (n <> 0)) (PreH2 : (k <> 0)) (PreH3 : (n = 0)) (PreH4 : (k >= 0)) (PreH5 : (n >= 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 200)) (PreH8 : (0 <= k)) (PreH9 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ False ”
.

Definition count_partitions_safety_wit_12 :=
forall (n: Z) (k: Z)  (PreH1 : (n <> 0)) (PreH2 : (n <> 0)) (PreH3 : (k >= 0)) (PreH4 : (n >= 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 200)) (PreH7 : (0 <= k)) (PreH8 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_partitions_safety_wit_13 :=
forall (n: Z) (k: Z)  (PreH1 : (n = 0)) (PreH2 : (k <> 0)) (PreH3 : (n = 0)) (PreH4 : (k >= 0)) (PreH5 : (n >= 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 200)) (PreH8 : (0 <= k)) (PreH9 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_partitions_safety_wit_14 :=
forall (n: Z) (k: Z)  (PreH1 : (k = 0)) (PreH2 : (n <> 0)) (PreH3 : (n <> 0)) (PreH4 : (k >= 0)) (PreH5 : (n >= 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 200)) (PreH8 : (0 <= k)) (PreH9 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_partitions_safety_wit_15 :=
forall (n: Z) (k: Z)  (PreH1 : (k <> 0)) (PreH2 : (n <> 0)) (PreH3 : (n <> 0)) (PreH4 : (k >= 0)) (PreH5 : (n >= 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 200)) (PreH8 : (0 <= k)) (PreH9 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_partitions_safety_wit_16 :=
forall (n: Z) (k: Z)  (PreH1 : (k = 1)) (PreH2 : (k <> 0)) (PreH3 : (n <> 0)) (PreH4 : (n <> 0)) (PreH5 : (k >= 0)) (PreH6 : (n >= 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 200)) (PreH9 : (0 <= k)) (PreH10 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_partitions_safety_wit_17 :=
forall (n: Z) (k: Z)  (PreH1 : (n < k)) (PreH2 : (k <> 1)) (PreH3 : (k <> 0)) (PreH4 : (n <> 0)) (PreH5 : (n <> 0)) (PreH6 : (k >= 0)) (PreH7 : (n >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 200)) (PreH10 : (0 <= k)) (PreH11 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_partitions_safety_wit_18 :=
(
forall (n: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (PartitionCount (n - k ) k retval_2 )) (PreH2 : (PartitionCount (n - 1 ) (k - 1 ) retval )) (PreH3 : (n >= k)) (PreH4 : (k <> 1)) (PreH5 : (k <> 0)) (PreH6 : (n <> 0)) (PreH7 : (n <> 0)) (PreH8 : (k >= 0)) (PreH9 : (n >= 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 200)) (PreH12 : (0 <= k)) (PreH13 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((retval + retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + retval_2 )) ”
) \/
(
forall (n: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (PartitionCount (n - k ) k retval_2 )) (PreH2 : (PartitionCount (n - 1 ) (k - 1 ) retval )) (PreH3 : (n >= k)) (PreH4 : (k <> 1)) (PreH5 : (k <> 0)) (PreH6 : (n <> 0)) (PreH7 : (n <> 0)) (PreH8 : (k >= 0)) (PreH9 : (n >= 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 200)) (PreH12 : (0 <= k)) (PreH13 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((retval + retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + retval_2 )) ”
).

Definition count_partitions_safety_wit_18_split_goal_1 :=
forall (n: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (PartitionCount (n - k ) k retval_2 )) (PreH2 : (PartitionCount (n - 1 ) (k - 1 ) retval )) (PreH3 : (n >= k)) (PreH4 : (k <> 1)) (PreH5 : (k <> 0)) (PreH6 : (n <> 0)) (PreH7 : (n <> 0)) (PreH8 : (k >= 0)) (PreH9 : (n >= 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 200)) (PreH12 : (0 <= k)) (PreH13 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((retval + retval_2 ) <= INT_MAX) ”
.

Definition count_partitions_safety_wit_18_split_goal_2 :=
forall (n: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (PartitionCount (n - k ) k retval_2 )) (PreH2 : (PartitionCount (n - 1 ) (k - 1 ) retval )) (PreH3 : (n >= k)) (PreH4 : (k <> 1)) (PreH5 : (k <> 0)) (PreH6 : (n <> 0)) (PreH7 : (n <> 0)) (PreH8 : (k >= 0)) (PreH9 : (n >= 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 200)) (PreH12 : (0 <= k)) (PreH13 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((INT_MIN) <= (retval + retval_2 )) ”
.

Definition count_partitions_safety_wit_19 :=
forall (n: Z) (k: Z)  (PreH1 : (n >= k)) (PreH2 : (k <> 1)) (PreH3 : (k <> 0)) (PreH4 : (n <> 0)) (PreH5 : (n <> 0)) (PreH6 : (k >= 0)) (PreH7 : (n >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 200)) (PreH10 : (0 <= k)) (PreH11 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition count_partitions_safety_wit_20 :=
forall (n: Z) (k: Z)  (PreH1 : (n >= k)) (PreH2 : (k <> 1)) (PreH3 : (k <> 0)) (PreH4 : (n <> 0)) (PreH5 : (n <> 0)) (PreH6 : (k >= 0)) (PreH7 : (n >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 200)) (PreH10 : (0 <= k)) (PreH11 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition count_partitions_safety_wit_21 :=
forall (n: Z) (k: Z)  (PreH1 : (n >= k)) (PreH2 : (k <> 1)) (PreH3 : (k <> 0)) (PreH4 : (n <> 0)) (PreH5 : (n <> 0)) (PreH6 : (k >= 0)) (PreH7 : (n >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 200)) (PreH10 : (0 <= k)) (PreH11 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_partitions_safety_wit_22 :=
forall (n: Z) (k: Z)  (PreH1 : (n >= k)) (PreH2 : (k <> 1)) (PreH3 : (k <> 0)) (PreH4 : (n <> 0)) (PreH5 : (n <> 0)) (PreH6 : (k >= 0)) (PreH7 : (n >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 200)) (PreH10 : (0 <= k)) (PreH11 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_partitions_safety_wit_23 :=
forall (n: Z) (k: Z) (retval: Z)  (PreH1 : (PartitionCount (n - 1 ) (k - 1 ) retval )) (PreH2 : (n >= k)) (PreH3 : (k <> 1)) (PreH4 : (k <> 0)) (PreH5 : (n <> 0)) (PreH6 : (n <> 0)) (PreH7 : (k >= 0)) (PreH8 : (n >= 0)) (PreH9 : (0 <= n)) (PreH10 : (n <= 200)) (PreH11 : (0 <= k)) (PreH12 : (k <= 6)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((n - k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - k )) ”
.

Definition count_partitions_return_wit_1 :=
(
forall (n: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (PartitionCount (n - k ) k retval_2 )) (PreH2 : (PartitionCount (n - 1 ) (k - 1 ) retval )) (PreH3 : (n >= k)) (PreH4 : (k <> 1)) (PreH5 : (k <> 0)) (PreH6 : (n <> 0)) (PreH7 : (n <> 0)) (PreH8 : (k >= 0)) (PreH9 : (n >= 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 200)) (PreH12 : (0 <= k)) (PreH13 : (k <= 6)),
  TT && emp 
|--
  “ (PartitionCount n k (retval + retval_2 ) ) ”
  &&  emp
) \/
(
forall (n: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (PartitionCount (n - k ) k retval_2 )) (PreH2 : (PartitionCount (n - 1 ) (k - 1 ) retval )) (PreH3 : (n >= k)) (PreH4 : (k <> 1)) (PreH5 : (k <> 0)) (PreH6 : (n <> 0)) (PreH7 : (n <> 0)) (PreH8 : (k >= 0)) (PreH9 : (n >= 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 200)) (PreH12 : (0 <= k)) (PreH13 : (k <= 6)),
  TT && emp 
|--
  “ (PartitionCount n k (retval + retval_2 ) ) ”
  &&  emp
).

Definition count_partitions_return_wit_1_split_goal_1 :=
forall (n: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (PartitionCount (n - k ) k retval_2 )) (PreH2 : (PartitionCount (n - 1 ) (k - 1 ) retval )) (PreH3 : (n >= k)) (PreH4 : (k <> 1)) (PreH5 : (k <> 0)) (PreH6 : (n <> 0)) (PreH7 : (n <> 0)) (PreH8 : (k >= 0)) (PreH9 : (n >= 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 200)) (PreH12 : (0 <= k)) (PreH13 : (k <= 6)),
  (PartitionCount n k (retval + retval_2 ) )
.

Definition count_partitions_return_wit_2 :=
(
forall (n: Z) (k: Z)  (PreH1 : (n < k)) (PreH2 : (k <> 1)) (PreH3 : (k <> 0)) (PreH4 : (n <> 0)) (PreH5 : (n <> 0)) (PreH6 : (k >= 0)) (PreH7 : (n >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 200)) (PreH10 : (0 <= k)) (PreH11 : (k <= 6)),
  TT && emp 
|--
  “ (PartitionCount n k 0 ) ”
  &&  emp
) \/
(
forall (n: Z) (k: Z)  (PreH1 : (n < k)) (PreH2 : (k <> 1)) (PreH3 : (k <> 0)) (PreH4 : (n <> 0)) (PreH5 : (n <> 0)) (PreH6 : (k >= 0)) (PreH7 : (n >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 200)) (PreH10 : (0 <= k)) (PreH11 : (k <= 6)),
  TT && emp 
|--
  “ (PartitionCount n k 0 ) ”
  &&  emp
).

Definition count_partitions_return_wit_2_split_goal_1 :=
forall (n: Z) (k: Z)  (PreH1 : (n < k)) (PreH2 : (k <> 1)) (PreH3 : (k <> 0)) (PreH4 : (n <> 0)) (PreH5 : (n <> 0)) (PreH6 : (k >= 0)) (PreH7 : (n >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 200)) (PreH10 : (0 <= k)) (PreH11 : (k <= 6)),
  (PartitionCount n k 0 )
.

Definition count_partitions_return_wit_3 :=
(
forall (n: Z) (k: Z)  (PreH1 : (k = 1)) (PreH2 : (k <> 0)) (PreH3 : (n <> 0)) (PreH4 : (n <> 0)) (PreH5 : (k >= 0)) (PreH6 : (n >= 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 200)) (PreH9 : (0 <= k)) (PreH10 : (k <= 6)),
  TT && emp 
|--
  “ (PartitionCount n k 1 ) ”
  &&  emp
) \/
(
forall (n: Z) (k: Z)  (PreH1 : (k = 1)) (PreH2 : (k <> 0)) (PreH3 : (n <> 0)) (PreH4 : (n <> 0)) (PreH5 : (k >= 0)) (PreH6 : (n >= 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 200)) (PreH9 : (0 <= k)) (PreH10 : (k <= 6)),
  TT && emp 
|--
  “ (PartitionCount n 1 1 ) ”
  &&  emp
).

Definition count_partitions_return_wit_3_split_goal_1 :=
forall (n: Z) (k: Z)  (PreH1 : (k = 1)) (PreH2 : (k <> 0)) (PreH3 : (n <> 0)) (PreH4 : (n <> 0)) (PreH5 : (k >= 0)) (PreH6 : (n >= 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 200)) (PreH9 : (0 <= k)) (PreH10 : (k <= 6)),
  (PartitionCount n 1 1 )
.

Definition count_partitions_return_wit_4 :=
(
forall (n: Z) (k: Z)  (PreH1 : (n = 0)) (PreH2 : (k <> 0)) (PreH3 : (n = 0)) (PreH4 : (k >= 0)) (PreH5 : (n >= 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 200)) (PreH8 : (0 <= k)) (PreH9 : (k <= 6)),
  TT && emp 
|--
  “ (PartitionCount n k 0 ) ”
  &&  emp
) \/
(
forall (n: Z) (k: Z)  (PreH1 : (n = 0)) (PreH2 : (k <> 0)) (PreH3 : (n = 0)) (PreH4 : (k >= 0)) (PreH5 : (n >= 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 200)) (PreH8 : (0 <= k)) (PreH9 : (k <= 6)),
  TT && emp 
|--
  “ (PartitionCount 0 k 0 ) ”
  &&  emp
).

Definition count_partitions_return_wit_4_split_goal_1 :=
forall (n: Z) (k: Z)  (PreH1 : (n = 0)) (PreH2 : (k <> 0)) (PreH3 : (n = 0)) (PreH4 : (k >= 0)) (PreH5 : (n >= 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 200)) (PreH8 : (0 <= k)) (PreH9 : (k <= 6)),
  (PartitionCount 0 k 0 )
.

Definition count_partitions_return_wit_5 :=
(
forall (n: Z) (k: Z)  (PreH1 : (k = 0)) (PreH2 : (n <> 0)) (PreH3 : (n <> 0)) (PreH4 : (k >= 0)) (PreH5 : (n >= 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 200)) (PreH8 : (0 <= k)) (PreH9 : (k <= 6)),
  TT && emp 
|--
  “ (PartitionCount n k 0 ) ”
  &&  emp
) \/
(
forall (n: Z) (k: Z)  (PreH1 : (k = 0)) (PreH2 : (n <> 0)) (PreH3 : (n <> 0)) (PreH4 : (k >= 0)) (PreH5 : (n >= 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 200)) (PreH8 : (0 <= k)) (PreH9 : (k <= 6)),
  TT && emp 
|--
  “ (PartitionCount n 0 0 ) ”
  &&  emp
).

Definition count_partitions_return_wit_5_split_goal_1 :=
forall (n: Z) (k: Z)  (PreH1 : (k = 0)) (PreH2 : (n <> 0)) (PreH3 : (n <> 0)) (PreH4 : (k >= 0)) (PreH5 : (n >= 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 200)) (PreH8 : (0 <= k)) (PreH9 : (k <= 6)),
  (PartitionCount n 0 0 )
.

Definition count_partitions_return_wit_6 :=
(
forall (n: Z) (k: Z)  (PreH1 : (k = 0)) (PreH2 : (n = 0)) (PreH3 : (k >= 0)) (PreH4 : (n >= 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 200)) (PreH7 : (0 <= k)) (PreH8 : (k <= 6)),
  TT && emp 
|--
  “ (PartitionCount n k 1 ) ”
  &&  emp
) \/
(
forall (n: Z) (k: Z)  (PreH1 : (k = 0)) (PreH2 : (n = 0)) (PreH3 : (k >= 0)) (PreH4 : (n >= 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 200)) (PreH7 : (0 <= k)) (PreH8 : (k <= 6)),
  TT && emp 
|--
  “ (PartitionCount 0 0 1 ) ”
  &&  emp
).

Definition count_partitions_return_wit_6_split_goal_1 :=
forall (n: Z) (k: Z)  (PreH1 : (k = 0)) (PreH2 : (n = 0)) (PreH3 : (k >= 0)) (PreH4 : (n >= 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 200)) (PreH7 : (0 <= k)) (PreH8 : (k <= 6)),
  (PartitionCount 0 0 1 )
.

Definition count_partitions_partial_solve_wit_1 :=
forall (n: Z) (k: Z)  (PreH1 : (n >= k)) (PreH2 : (k <> 1)) (PreH3 : (k <> 0)) (PreH4 : (n <> 0)) (PreH5 : (n <> 0)) (PreH6 : (k >= 0)) (PreH7 : (n >= 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 200)) (PreH10 : (0 <= k)) (PreH11 : (k <= 6)),
  TT && emp 
|--
  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) <= 200) ”
  &&  “ (0 <= (k - 1 )) ”
  &&  “ ((k - 1 ) <= 6) ”
  &&  “ (n >= k) ”
  &&  “ (k <> 1) ”
  &&  “ (k <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (k >= 0) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 6) ”
  &&  emp
.

Definition count_partitions_partial_solve_wit_2 :=
forall (n: Z) (k: Z) (retval: Z)  (PreH1 : (PartitionCount (n - 1 ) (k - 1 ) retval )) (PreH2 : (n >= k)) (PreH3 : (k <> 1)) (PreH4 : (k <> 0)) (PreH5 : (n <> 0)) (PreH6 : (n <> 0)) (PreH7 : (k >= 0)) (PreH8 : (n >= 0)) (PreH9 : (0 <= n)) (PreH10 : (n <= 200)) (PreH11 : (0 <= k)) (PreH12 : (k <= 6)),
  TT && emp 
|--
  “ (0 <= (n - k )) ”
  &&  “ ((n - k ) <= 200) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (PartitionCount (n - 1 ) (k - 1 ) retval ) ”
  &&  “ (n >= k) ”
  &&  “ (k <> 1) ”
  &&  “ (k <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (k >= 0) ”
  &&  “ (n >= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 6) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_count_partitions_safety_wit_1 : count_partitions_safety_wit_1.
Axiom proof_of_count_partitions_safety_wit_2 : count_partitions_safety_wit_2.
Axiom proof_of_count_partitions_safety_wit_3 : count_partitions_safety_wit_3.
Axiom proof_of_count_partitions_safety_wit_4 : count_partitions_safety_wit_4.
Axiom proof_of_count_partitions_safety_wit_5 : count_partitions_safety_wit_5.
Axiom proof_of_count_partitions_safety_wit_6 : count_partitions_safety_wit_6.
Axiom proof_of_count_partitions_safety_wit_7 : count_partitions_safety_wit_7.
Axiom proof_of_count_partitions_safety_wit_8 : count_partitions_safety_wit_8.
Axiom proof_of_count_partitions_safety_wit_9 : count_partitions_safety_wit_9.
Axiom proof_of_count_partitions_safety_wit_10 : count_partitions_safety_wit_10.
Axiom proof_of_count_partitions_safety_wit_11 : count_partitions_safety_wit_11.
Axiom proof_of_count_partitions_safety_wit_12 : count_partitions_safety_wit_12.
Axiom proof_of_count_partitions_safety_wit_13 : count_partitions_safety_wit_13.
Axiom proof_of_count_partitions_safety_wit_14 : count_partitions_safety_wit_14.
Axiom proof_of_count_partitions_safety_wit_15 : count_partitions_safety_wit_15.
Axiom proof_of_count_partitions_safety_wit_16 : count_partitions_safety_wit_16.
Axiom proof_of_count_partitions_safety_wit_17 : count_partitions_safety_wit_17.
Axiom proof_of_count_partitions_safety_wit_18 : count_partitions_safety_wit_18.
Axiom proof_of_count_partitions_safety_wit_19 : count_partitions_safety_wit_19.
Axiom proof_of_count_partitions_safety_wit_20 : count_partitions_safety_wit_20.
Axiom proof_of_count_partitions_safety_wit_21 : count_partitions_safety_wit_21.
Axiom proof_of_count_partitions_safety_wit_22 : count_partitions_safety_wit_22.
Axiom proof_of_count_partitions_safety_wit_23 : count_partitions_safety_wit_23.
Axiom proof_of_count_partitions_return_wit_1 : count_partitions_return_wit_1.
Axiom proof_of_count_partitions_return_wit_2 : count_partitions_return_wit_2.
Axiom proof_of_count_partitions_return_wit_3 : count_partitions_return_wit_3.
Axiom proof_of_count_partitions_return_wit_4 : count_partitions_return_wit_4.
Axiom proof_of_count_partitions_return_wit_5 : count_partitions_return_wit_5.
Axiom proof_of_count_partitions_return_wit_6 : count_partitions_return_wit_6.
Axiom proof_of_count_partitions_partial_solve_wit_1 : count_partitions_partial_solve_wit_1.
Axiom proof_of_count_partitions_partial_solve_wit_2 : count_partitions_partial_solve_wit_2.

End VC_Correct.
