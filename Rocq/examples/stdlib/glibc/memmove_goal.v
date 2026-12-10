From SimpleC.Verification Require Import VCPrelude.
Import Snaive_C_Rules64.
Require Import SimpleC.EE.stdlib.glibc.memmove_lib.
Require Import SimpleC.EE.stdlib.glibc.memmove_contract_lib.
Local Open Scope sac.

(*----- Function memmove -----*)

Definition memmove_safety_wit_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (0 <= n1)) (PreH3 : (0 <= n2)) (PreH4 : (n = 0)) (PreH5 : (mm_separated b1 n1 b2 n2 )) (PreH6 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memmove_safety_wit_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (0 <= n1)) (PreH3 : (0 <= n2)) (PreH4 : (0 <= src)) (PreH5 : ((src + (n * 1)) <= UINT64_MAX)) (PreH6 : (0 <= dest)) (PreH7 : ((dest + (n * 1)) <= UINT64_MAX)) (PreH8 : (mm_separated b1 n1 b2 n2 )) (PreH9 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memmove_safety_wit_3 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (0 <= n)) (PreH3 : (0 <= n1)) (PreH4 : (0 <= n2)) (PreH5 : (n = 0)) (PreH6 : (mm_separated b1 n1 b2 n2 )) (PreH7 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  “ False ”
.

Definition memmove_return_wit_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : ((unsigned_last_nbits ((dest - src )) (64)) >= n)) (PreH2 : (n <> 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= n1)) (PreH5 : (0 <= n2)) (PreH6 : (0 <= src)) (PreH7 : ((src + (n * 1)) <= UINT64_MAX)) (PreH8 : (0 <= dest)) (PreH9 : ((dest + (n * 1)) <= UINT64_MAX)) (PreH10 : (mm_separated b1 n1 b2 n2 )) (PreH11 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )
|--
  “ (dest = dest) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )
.

Definition memmove_return_wit_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : ((unsigned_last_nbits ((dest - src )) (64)) < n)) (PreH2 : (n <> 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= n1)) (PreH5 : (0 <= n2)) (PreH6 : (0 <= src)) (PreH7 : ((src + (n * 1)) <= UINT64_MAX)) (PreH8 : (0 <= dest)) (PreH9 : ((dest + (n * 1)) <= UINT64_MAX)) (PreH10 : (mm_separated b1 n1 b2 n2 )) (PreH11 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )
|--
  “ (dest = dest) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )
.

Definition memmove_return_wit_3 :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (n = 0)) (PreH2 : (0 <= n)) (PreH3 : (0 <= n1)) (PreH4 : (0 <= n2)) (PreH5 : (n = 0)) (PreH6 : (mm_separated b1 n1 b2 n2 )) (PreH7 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  “ (dest = dest) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (n = 0)) (PreH2 : (0 <= n)) (PreH3 : (0 <= n1)) (PreH4 : (0 <= n2)) (PreH5 : (n = 0)) (PreH6 : (mm_separated b1 n1 b2 n2 )) (PreH7 : (mm_access m src dest n b1 n1 b2 n2 )),
  TT && emp 
|--
  “ ((mm_cells (b1) (n1) (m)) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (0))))) ”
  &&  “ ((mm_cells (b2) (n2) (m)) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (0))))) ”
  &&  emp
).

Definition memmove_return_wit_3_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (n = 0)) (PreH2 : (0 <= n)) (PreH3 : (0 <= n1)) (PreH4 : (0 <= n2)) (PreH5 : (n = 0)) (PreH6 : (mm_separated b1 n1 b2 n2 )) (PreH7 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((mm_cells (b1) (n1) (m)) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (0)))))
.

Definition memmove_return_wit_3_split_goal_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (n = 0)) (PreH2 : (0 <= n)) (PreH3 : (0 <= n1)) (PreH4 : (0 <= n2)) (PreH5 : (n = 0)) (PreH6 : (mm_separated b1 n1 b2 n2 )) (PreH7 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((mm_cells (b2) (n2) (m)) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (0)))))
.

Definition memmove_return_wit_4 :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (n = 0)) (PreH2 : (0 <= n)) (PreH3 : (0 <= n1)) (PreH4 : (0 <= n2)) (PreH5 : (0 <= src)) (PreH6 : ((src + (n * 1)) <= UINT64_MAX)) (PreH7 : (0 <= dest)) (PreH8 : ((dest + (n * 1)) <= UINT64_MAX)) (PreH9 : (mm_separated b1 n1 b2 n2 )) (PreH10 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  “ (dest = dest) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (n = 0)) (PreH2 : (0 <= n)) (PreH3 : (0 <= n1)) (PreH4 : (0 <= n2)) (PreH5 : (0 <= src)) (PreH6 : ((src + (n * 1)) <= UINT64_MAX)) (PreH7 : (0 <= dest)) (PreH8 : ((dest + (n * 1)) <= UINT64_MAX)) (PreH9 : (mm_separated b1 n1 b2 n2 )) (PreH10 : (mm_access m src dest n b1 n1 b2 n2 )),
  TT && emp 
|--
  “ ((mm_cells (b1) (n1) (m)) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (0))))) ”
  &&  “ ((mm_cells (b2) (n2) (m)) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (0))))) ”
  &&  emp
).

Definition memmove_return_wit_4_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (n = 0)) (PreH2 : (0 <= n)) (PreH3 : (0 <= n1)) (PreH4 : (0 <= n2)) (PreH5 : (0 <= src)) (PreH6 : ((src + (n * 1)) <= UINT64_MAX)) (PreH7 : (0 <= dest)) (PreH8 : ((dest + (n * 1)) <= UINT64_MAX)) (PreH9 : (mm_separated b1 n1 b2 n2 )) (PreH10 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((mm_cells (b1) (n1) (m)) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (0)))))
.

Definition memmove_return_wit_4_split_goal_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (n = 0)) (PreH2 : (0 <= n)) (PreH3 : (0 <= n1)) (PreH4 : (0 <= n2)) (PreH5 : (0 <= src)) (PreH6 : ((src + (n * 1)) <= UINT64_MAX)) (PreH7 : (0 <= dest)) (PreH8 : ((dest + (n * 1)) <= UINT64_MAX)) (PreH9 : (mm_separated b1 n1 b2 n2 )) (PreH10 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((mm_cells (b2) (n2) (m)) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (0)))))
.

Definition memmove_partial_solve_wit_1_pure :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : ((unsigned_last_nbits ((dest - src )) (64)) >= n)) (PreH2 : (n <> 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= n1)) (PreH5 : (0 <= n2)) (PreH6 : (0 <= src)) (PreH7 : ((src + (n * 1)) <= UINT64_MAX)) (PreH8 : (0 <= dest)) (PreH9 : ((dest + (n * 1)) <= UINT64_MAX)) (PreH10 : (mm_separated b1 n1 b2 n2 )) (PreH11 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "srcp" ) )) # UInt64  |-> src)
  **  ((( &( "dstp" ) )) # UInt64  |-> dest)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  “ (mm_forward_ok src dest n ) ”
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (n <= UINT64_MAX)) (PreH2 : (dest <= UINT64_MAX)) (PreH3 : (src <= UINT64_MAX)) (PreH4 : (n >= 0)) (PreH5 : (dest >= 0)) (PreH6 : (src >= 0)) (PreH7 : ((unsigned_last_nbits ((dest - src )) (64)) >= n)) (PreH8 : (n <> 0)) (PreH9 : (0 <= n)) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * 1)) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * 1)) <= UINT64_MAX)) (PreH16 : (mm_separated b1 n1 b2 n2 )) (PreH17 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "srcp" ) )) # UInt64  |-> src)
  **  ((( &( "dstp" ) )) # UInt64  |-> dest)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  “ (mm_forward_ok src dest n ) ”
).

Definition memmove_partial_solve_wit_1_pure_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (n <= UINT64_MAX)) (PreH2 : (dest <= UINT64_MAX)) (PreH3 : (src <= UINT64_MAX)) (PreH4 : (n >= 0)) (PreH5 : (dest >= 0)) (PreH6 : (src >= 0)) (PreH7 : ((unsigned_last_nbits ((dest - src )) (64)) >= n)) (PreH8 : (n <> 0)) (PreH9 : (0 <= n)) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * 1)) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * 1)) <= UINT64_MAX)) (PreH16 : (mm_separated b1 n1 b2 n2 )) (PreH17 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "srcp" ) )) # UInt64  |-> src)
  **  ((( &( "dstp" ) )) # UInt64  |-> dest)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  “ (mm_forward_ok src dest n ) ”
.

Definition memmove_partial_solve_wit_1_aux :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : ((unsigned_last_nbits ((dest - src )) (64)) >= n)) (PreH2 : (n <> 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= n1)) (PreH5 : (0 <= n2)) (PreH6 : (0 <= src)) (PreH7 : ((src + (n * 1)) <= UINT64_MAX)) (PreH8 : (0 <= dest)) (PreH9 : ((dest + (n * 1)) <= UINT64_MAX)) (PreH10 : (mm_separated b1 n1 b2 n2 )) (PreH11 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  “ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (mm_forward_ok src dest n ) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  “ ((unsigned_last_nbits ((dest - src )) (64)) >= n) ”
  &&  “ (n <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * 1)) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * 1)) <= UINT64_MAX) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
.

Definition memmove_partial_solve_wit_1 := memmove_partial_solve_wit_1_pure -> memmove_partial_solve_wit_1_aux.

Definition memmove_partial_solve_wit_2_pure :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : ((unsigned_last_nbits ((dest - src )) (64)) < n)) (PreH2 : (n <> 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= n1)) (PreH5 : (0 <= n2)) (PreH6 : (0 <= src)) (PreH7 : ((src + (n * 1)) <= UINT64_MAX)) (PreH8 : (0 <= dest)) (PreH9 : ((dest + (n * 1)) <= UINT64_MAX)) (PreH10 : (mm_separated b1 n1 b2 n2 )) (PreH11 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "srcp" ) )) # UInt64  |-> src)
  **  ((( &( "dstp" ) )) # UInt64  |-> dest)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  “ (src <= dest) ”
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (n <= UINT64_MAX)) (PreH2 : (dest <= UINT64_MAX)) (PreH3 : (src <= UINT64_MAX)) (PreH4 : (n >= 0)) (PreH5 : (dest >= 0)) (PreH6 : (src >= 0)) (PreH7 : ((unsigned_last_nbits ((dest - src )) (64)) < n)) (PreH8 : (n <> 0)) (PreH9 : (0 <= n)) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * 1)) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * 1)) <= UINT64_MAX)) (PreH16 : (mm_separated b1 n1 b2 n2 )) (PreH17 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "srcp" ) )) # UInt64  |-> src)
  **  ((( &( "dstp" ) )) # UInt64  |-> dest)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  “ (src <= dest) ”
).

Definition memmove_partial_solve_wit_2_pure_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (n <= UINT64_MAX)) (PreH2 : (dest <= UINT64_MAX)) (PreH3 : (src <= UINT64_MAX)) (PreH4 : (n >= 0)) (PreH5 : (dest >= 0)) (PreH6 : (src >= 0)) (PreH7 : ((unsigned_last_nbits ((dest - src )) (64)) < n)) (PreH8 : (n <> 0)) (PreH9 : (0 <= n)) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * 1)) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * 1)) <= UINT64_MAX)) (PreH16 : (mm_separated b1 n1 b2 n2 )) (PreH17 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "srcp" ) )) # UInt64  |-> src)
  **  ((( &( "dstp" ) )) # UInt64  |-> dest)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  “ (src <= dest) ”
.

Definition memmove_partial_solve_wit_2_aux :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : ((unsigned_last_nbits ((dest - src )) (64)) < n)) (PreH2 : (n <> 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= n1)) (PreH5 : (0 <= n2)) (PreH6 : (0 <= src)) (PreH7 : ((src + (n * 1)) <= UINT64_MAX)) (PreH8 : (0 <= dest)) (PreH9 : ((dest + (n * 1)) <= UINT64_MAX)) (PreH10 : (mm_separated b1 n1 b2 n2 )) (PreH11 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  “ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (src <= dest) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  “ ((unsigned_last_nbits ((dest - src )) (64)) < n) ”
  &&  “ (n <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * 1)) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * 1)) <= UINT64_MAX) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
.

Definition memmove_partial_solve_wit_2 := memmove_partial_solve_wit_2_pure -> memmove_partial_solve_wit_2_aux.

(* Shallow FunAssertion specs for memmove. *)
Definition memmove_sig : FuncSig := ([ * void;  * void; u64],  * void)%ctype.

Definition memmove_byte_memory_spec : Spec memmove_sig :=
  fun F =>
ALL (b1: Z),
ALL (n1: Z),
ALL (b2: Z),
ALL (n2: Z),
ALL (m: mm_memory),
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '(dest, (src, n)) =>
(orp
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (n = 0) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * 1)) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * 1)) <= UINT64_MAX) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))))
  (fun '(dest, (src, n)) retval =>
  (“ (retval = dest) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )))
  F.

Definition memmove_empty_copy : Spec memmove_sig :=
  fun F =>
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '(dest, (src, n)) =>
  (“ (n = 0) ”
  &&  emp))
  (fun '(dest, (src, n)) retval =>
  (“ (retval = dest) ”
  &&  emp))
  F.

Definition memmove_same_range : Spec memmove_sig :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '(dest, (src, n)) =>
  (“ (0 <= n) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (dest = src) ”
  &&  “ (0 <= src) ”
  &&  “ (src <= (UINT64_MAX - n )) ”
  &&  (UCharArray.full src n xs )))
  (fun '(dest, (src, n)) retval =>
  (“ (retval = dest) ”
  &&  (UCharArray.full src n xs )))
  F.

Definition memmove_right_overlap : Spec memmove_sig :=
  fun F =>
ALL (xs: (@list Z)),
ALL (h: Z),
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '(dest, (src, n)) =>
  (“ (((@Zlength Z) (xs)) = n) ”
  &&  “ (0 < h) ”
  &&  “ (h < n) ”
  &&  “ (dest = (src + (h * sizeof(UCHAR)))) ”
  &&  “ (0 <= src) ”
  &&  “ (dest <= (UINT64_MAX - n )) ”
  &&  (UCharArray.full src n xs )
  **  (UCharArray.undef_full (src + (n * sizeof(UCHAR))) h )))
  (fun '(dest, (src, n)) retval =>
  (“ (retval = dest) ”
  &&  (UCharArray.full src h ((@sublist Z) (0) (h) (xs)) )
  **  (UCharArray.full dest n xs )))
  F.

Definition memmove_left_overlap : Spec memmove_sig :=
  fun F =>
ALL (xs: (@list Z)),
ALL (h: Z),
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '(dest, (src, n)) =>
  (“ (((@Zlength Z) (xs)) = n) ”
  &&  “ (0 < h) ”
  &&  “ (h < n) ”
  &&  “ (src = (dest + (h * sizeof(UCHAR)))) ”
  &&  “ (0 <= dest) ”
  &&  “ (src <= (UINT64_MAX - n )) ”
  &&  (UCharArray.undef_full dest h )
  **  (UCharArray.full src n xs )))
  (fun '(dest, (src, n)) retval =>
  (“ (retval = dest) ”
  &&  (UCharArray.full dest n xs )
  **  (UCharArray.full (dest + (n * sizeof(UCHAR))) h ((@sublist Z) ((n - h )) (n) (xs)) )))
  F.

Definition memmove_separated : Spec memmove_sig :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '(dest, (src, n)) =>
  (“ (0 <= n) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (0 <= src) ”
  &&  “ (src <= (UINT64_MAX - n )) ”
  &&  “ (0 <= dest) ”
  &&  “ (dest <= (UINT64_MAX - n )) ”
  &&  (UCharArray.full src n xs )
  **  (UCharArray.undef_full dest n )))
  (fun '(dest, (src, n)) retval =>
  (“ (retval = dest) ”
  &&  (UCharArray.full src n xs )
  **  (UCharArray.full dest n xs )))
  F.

Definition memmove_byte_memory_spec_entail_empty_copy :=
forall (dest: Z) (src: Z) (n: Z) ,
  (“ (n = 0) ”
  &&  emp)
|--
EX (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) ,
(orp
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (n = 0) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * 1)) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * 1)) <= UINT64_MAX) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )))
  **
  (ALL (retval: Z),
  (“ (retval = dest) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) ))
  -*
  (“ (retval = dest) ”
  &&  emp))
.

Definition memmove_byte_memory_spec_entail_same_range :=
forall (xs: (@list Z)) (dest: Z) (src: Z) (n: Z) ,
  (“ (0 <= n) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (dest = src) ”
  &&  “ (0 <= src) ”
  &&  “ (src <= (UINT64_MAX - n )) ”
  &&  (UCharArray.full src n xs ))
|--
EX (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) ,
(orp
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (n = 0) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * 1)) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * 1)) <= UINT64_MAX) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )))
  **
  (ALL (retval: Z),
  (“ (retval = dest) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) ))
  -*
  (“ (retval = dest) ”
  &&  (UCharArray.full src n xs )))
.

Definition memmove_byte_memory_spec_entail_right_overlap :=
forall (xs: (@list Z)) (h: Z) (dest: Z) (src: Z) (n: Z) ,
  (“ (((@Zlength Z) (xs)) = n) ”
  &&  “ (0 < h) ”
  &&  “ (h < n) ”
  &&  “ (dest = (src + (h * sizeof(UCHAR)))) ”
  &&  “ (0 <= src) ”
  &&  “ (dest <= (UINT64_MAX - n )) ”
  &&  (UCharArray.full src n xs )
  **  (UCharArray.undef_full (src + (n * sizeof(UCHAR))) h ))
|--
EX (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) ,
(orp
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (n = 0) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * 1)) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * 1)) <= UINT64_MAX) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )))
  **
  (ALL (retval: Z),
  (“ (retval = dest) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) ))
  -*
  (“ (retval = dest) ”
  &&  (UCharArray.full src h ((@sublist Z) (0) (h) (xs)) )
  **  (UCharArray.full dest n xs )))
.

Definition memmove_byte_memory_spec_entail_left_overlap :=
forall (xs: (@list Z)) (h: Z) (dest: Z) (src: Z) (n: Z) ,
  (“ (((@Zlength Z) (xs)) = n) ”
  &&  “ (0 < h) ”
  &&  “ (h < n) ”
  &&  “ (src = (dest + (h * sizeof(UCHAR)))) ”
  &&  “ (0 <= dest) ”
  &&  “ (src <= (UINT64_MAX - n )) ”
  &&  (UCharArray.undef_full dest h )
  **  (UCharArray.full src n xs ))
|--
EX (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) ,
(orp
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (n = 0) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * 1)) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * 1)) <= UINT64_MAX) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )))
  **
  (ALL (retval: Z),
  (“ (retval = dest) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) ))
  -*
  (“ (retval = dest) ”
  &&  (UCharArray.full dest n xs )
  **  (UCharArray.full (dest + (n * sizeof(UCHAR))) h ((@sublist Z) ((n - h )) (n) (xs)) )))
.

Definition memmove_byte_memory_spec_entail_separated :=
forall (xs: (@list Z)) (dest: Z) (src: Z) (n: Z) ,
  (“ (0 <= n) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (0 <= src) ”
  &&  “ (src <= (UINT64_MAX - n )) ”
  &&  “ (0 <= dest) ”
  &&  “ (dest <= (UINT64_MAX - n )) ”
  &&  (UCharArray.full src n xs )
  **  (UCharArray.undef_full dest n ))
|--
EX (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) ,
(orp
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (n = 0) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * 1)) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * 1)) <= UINT64_MAX) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )))
  **
  (ALL (retval: Z),
  (“ (retval = dest) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) ))
  -*
  (“ (retval = dest) ”
  &&  (UCharArray.full src n xs )
  **  (UCharArray.full dest n xs )))
.

(* Shallow FunAssertion specs for mm_copy_forward. *)
Definition mm_copy_forward_sig : FuncSig := ([ * u8;  * u8; u64], void)%ctype.

Definition mm_copy_forward_default : Spec mm_copy_forward_sig :=
  fun F =>
ALL (b1: Z),
ALL (n1: Z),
ALL (b2: Z),
ALL (n2: Z),
ALL (m: mm_memory),
HoareFun ([ * u8;  * u8; u64], void)%ctype
  (fun '(dest, (src, n)) =>
(orp
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (dest <= src) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= dest) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))))
  (fun '(dest, (src, n)) (_ : unit) =>
  ((UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )))
  F.

Definition mm_copy_forward_direction_spec : Spec mm_copy_forward_sig :=
  fun F =>
ALL (b1: Z),
ALL (n1: Z),
ALL (b2: Z),
ALL (n2: Z),
ALL (m: mm_memory),
HoareFun ([ * u8;  * u8; u64], void)%ctype
  (fun '(dest, (src, n)) =>
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (mm_forward_ok src dest n ) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )))
  (fun '(dest, (src, n)) (_ : unit) =>
  ((UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )))
  F.

Definition mm_copy_forward_default_entail_direction_spec :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) ,
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (mm_forward_ok src dest n ) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))
|--
EX (b1_2: Z) (n1_2: Z) (b2_2: Z) (n2_2: Z) (m_2: mm_memory) ,
(orp
  (“ (0 <= n) ”
  &&  “ (0 <= n1_2) ”
  &&  “ (0 <= n2_2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (dest <= src) ”
  &&  “ (mm_separated b1_2 n1_2 b2_2 n2_2 ) ”
  &&  “ (mm_access m_2 src dest n b1_2 n1_2 b2_2 n2_2 ) ”
  &&  (UCharArray.mixed_full b1_2 n1_2 (mm_cells (b1_2) (n1_2) (m_2)) )
  **  (UCharArray.mixed_full b2_2 n2_2 (mm_cells (b2_2) (n2_2) (m_2)) ))
  (“ (0 <= n) ”
  &&  “ (0 <= n1_2) ”
  &&  “ (0 <= n2_2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= dest) ”
  &&  “ (mm_separated b1_2 n1_2 b2_2 n2_2 ) ”
  &&  “ (mm_access m_2 src dest n b1_2 n1_2 b2_2 n2_2 ) ”
  &&  (UCharArray.mixed_full b1_2 n1_2 (mm_cells (b1_2) (n1_2) (m_2)) )
  **  (UCharArray.mixed_full b2_2 n2_2 (mm_cells (b2_2) (n2_2) (m_2)) )))
  **
  (  ((UCharArray.mixed_full b1_2 n1_2 (mm_cells (b1_2) (n1_2) ((mm_snapshot (m_2) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2_2 n2_2 (mm_cells (b2_2) (n2_2) ((mm_snapshot (m_2) (src) (dest) (n)))) ))
  -*
  ((UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )))
.

Module Type VC_Correct.


Axiom proof_of_memmove_safety_wit_1 : memmove_safety_wit_1.
Axiom proof_of_memmove_safety_wit_2 : memmove_safety_wit_2.
Axiom proof_of_memmove_safety_wit_3 : memmove_safety_wit_3.
Axiom proof_of_memmove_return_wit_1 : memmove_return_wit_1.
Axiom proof_of_memmove_return_wit_2 : memmove_return_wit_2.
Axiom proof_of_memmove_return_wit_3 : memmove_return_wit_3.
Axiom proof_of_memmove_return_wit_4 : memmove_return_wit_4.
Axiom proof_of_memmove_partial_solve_wit_1_pure : memmove_partial_solve_wit_1_pure.
Axiom proof_of_memmove_partial_solve_wit_1 : memmove_partial_solve_wit_1.
Axiom proof_of_memmove_partial_solve_wit_2_pure : memmove_partial_solve_wit_2_pure.
Axiom proof_of_memmove_partial_solve_wit_2 : memmove_partial_solve_wit_2.
Axiom proof_of_memmove_byte_memory_spec_entail_empty_copy : memmove_byte_memory_spec_entail_empty_copy.
Axiom proof_of_memmove_byte_memory_spec_entail_same_range : memmove_byte_memory_spec_entail_same_range.
Axiom proof_of_memmove_byte_memory_spec_entail_right_overlap : memmove_byte_memory_spec_entail_right_overlap.
Axiom proof_of_memmove_byte_memory_spec_entail_left_overlap : memmove_byte_memory_spec_entail_left_overlap.
Axiom proof_of_memmove_byte_memory_spec_entail_separated : memmove_byte_memory_spec_entail_separated.
Axiom proof_of_mm_copy_forward_default_entail_direction_spec : mm_copy_forward_default_entail_direction_spec.

End VC_Correct.
