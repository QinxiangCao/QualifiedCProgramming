From SimpleC.Verification Require Import VCPrelude.
Import Snaive_C_Rules64.
Require Import SimpleC.EE.stdlib.glibc.memmove_lib.
Require Import SimpleC.EE.stdlib.glibc.memmove_contract_lib.
Local Open Scope sac.

(*----- Function mm_copy_forward -----*)

Definition mm_copy_forward_safety_wit_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (0 <= i)) (PreH2 : (i <= n)) (PreH3 : (remaining = (n - i ))) (PreH4 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH6 : (0 <= n1)) (PreH7 : (0 <= n2)) (PreH8 : (0 <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH10 : (0 <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH12 : (dest <= src)) (PreH13 : (mm_separated b1 n1 b2 n2 )) (PreH14 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mm_copy_forward_safety_wit_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (0 <= i)) (PreH2 : (i <= n)) (PreH3 : (remaining = (n - i ))) (PreH4 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH6 : (0 <= n1)) (PreH7 : (0 <= n2)) (PreH8 : (0 <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH10 : (0 <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH13 : (mm_separated b1 n1 b2 n2 )) (PreH14 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mm_copy_forward_safety_wit_3 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i ))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : (dest <= src)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mm_copy_forward_safety_wit_4 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i ))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mm_copy_forward_safety_wit_5 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i ))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : (dest <= src)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + (1 * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mm_copy_forward_safety_wit_6 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i ))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + (1 * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mm_copy_forward_safety_wit_7 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i ))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : (dest <= src)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_write ((mm_snapshot (m) (src) (dest) (((n - (remaining - 1 ) ) - 1 )))) (dest_2) (((@Some Z) (retval)))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_write ((mm_snapshot (m) (src) (dest) (((n - (remaining - 1 ) ) - 1 )))) (dest_2) (((@Some Z) (retval)))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + (1 * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mm_copy_forward_safety_wit_8 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i ))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_write ((mm_snapshot (m) (src) (dest) (((n - (remaining - 1 ) ) - 1 )))) (dest_2) (((@Some Z) (retval)))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_write ((mm_snapshot (m) (src) (dest) (((n - (remaining - 1 ) ) - 1 )))) (dest_2) (((@Some Z) (retval)))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + (1 * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mm_copy_forward_entail_wit_1_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (0 <= n1)) (PreH3 : (0 <= n2)) (PreH4 : (0 <= src)) (PreH5 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH6 : (0 <= dest)) (PreH7 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH8 : (dest <= src)) (PreH9 : (mm_separated b1 n1 b2 n2 )) (PreH10 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  (EX (i: Z) ,
  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (n = (n - i )) ”
  &&  “ (src = (src + (i * sizeof(UCHAR)))) ”
  &&  “ (dest = (dest + (i * sizeof(UCHAR)))) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (dest <= src) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) ))
  ||
  (EX (i: Z) ,
  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (n = (n - i )) ”
  &&  “ (src = (src + (i * sizeof(UCHAR)))) ”
  &&  “ (dest = (dest + (i * sizeof(UCHAR)))) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= dest) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) ))
.

Definition mm_copy_forward_entail_wit_1_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (0 <= n1)) (PreH3 : (0 <= n2)) (PreH4 : (0 <= src)) (PreH5 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH6 : (0 <= dest)) (PreH7 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH8 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH9 : (mm_separated b1 n1 b2 n2 )) (PreH10 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  (EX (i: Z) ,
  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (n = (n - i )) ”
  &&  “ (src = (src + (i * sizeof(UCHAR)))) ”
  &&  “ (dest = (dest + (i * sizeof(UCHAR)))) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (dest <= src) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) ))
  ||
  (EX (i: Z) ,
  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (n = (n - i )) ”
  &&  “ (src = (src + (i * sizeof(UCHAR)))) ”
  &&  “ (dest = (dest + (i * sizeof(UCHAR)))) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= dest) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) ))
.

Definition mm_copy_forward_entail_wit_2_1 :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i ))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : (dest <= src)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_write ((mm_snapshot (m) (src) (dest) (((n - (remaining - 1 ) ) - 1 )))) (dest_2) (((@Some Z) (retval)))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_write ((mm_snapshot (m) (src) (dest) (((n - (remaining - 1 ) ) - 1 )))) (dest_2) (((@Some Z) (retval)))))) )
|--
  EX (i_2: Z) ,
  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ ((remaining - 1 ) = (n - i_2 )) ”
  &&  “ ((src_2 + (1 * sizeof(UCHAR))) = (src + (i_2 * sizeof(UCHAR)))) ”
  &&  “ ((dest_2 + (1 * sizeof(UCHAR))) = (dest + (i_2 * sizeof(UCHAR)))) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (dest <= src) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i_2)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i_2)))) )
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i ))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : (dest <= src)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  TT && emp 
|--
  EX (i_2: Z) ,
  “ ((mm_cells (b2) (n2) ((mm_write ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))) ((dest + (i * sizeof(UCHAR)))) (((@Some Z) (retval)))))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i_2))))) ”
  &&  “ ((mm_cells (b1) (n1) ((mm_write ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))) ((dest + (i * sizeof(UCHAR)))) (((@Some Z) (retval)))))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i_2))))) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (((n - i ) - 1 ) = (n - i_2 )) ”
  &&  “ (((src + (i * sizeof(UCHAR))) + (1 * sizeof(UCHAR))) = (src + (i_2 * sizeof(UCHAR)))) ”
  &&  “ (((dest + (i * sizeof(UCHAR))) + (1 * sizeof(UCHAR))) = (dest + (i_2 * sizeof(UCHAR)))) ”
  &&  emp
).

Definition mm_copy_forward_entail_wit_2_2 :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i ))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_write ((mm_snapshot (m) (src) (dest) (((n - (remaining - 1 ) ) - 1 )))) (dest_2) (((@Some Z) (retval)))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_write ((mm_snapshot (m) (src) (dest) (((n - (remaining - 1 ) ) - 1 )))) (dest_2) (((@Some Z) (retval)))))) )
|--
  EX (i_2: Z) ,
  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ ((remaining - 1 ) = (n - i_2 )) ”
  &&  “ ((src_2 + (1 * sizeof(UCHAR))) = (src + (i_2 * sizeof(UCHAR)))) ”
  &&  “ ((dest_2 + (1 * sizeof(UCHAR))) = (dest + (i_2 * sizeof(UCHAR)))) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= dest) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i_2)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i_2)))) )
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i ))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  TT && emp 
|--
  EX (i_2: Z) ,
  “ ((mm_cells (b2) (n2) ((mm_write ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))) ((dest + (i * sizeof(UCHAR)))) (((@Some Z) (retval)))))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i_2))))) ”
  &&  “ ((mm_cells (b1) (n1) ((mm_write ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))) ((dest + (i * sizeof(UCHAR)))) (((@Some Z) (retval)))))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i_2))))) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (((n - i ) - 1 ) = (n - i_2 )) ”
  &&  “ (((src + (i * sizeof(UCHAR))) + (1 * sizeof(UCHAR))) = (src + (i_2 * sizeof(UCHAR)))) ”
  &&  “ (((dest + (i * sizeof(UCHAR))) + (1 * sizeof(UCHAR))) = (dest + (i_2 * sizeof(UCHAR)))) ”
  &&  emp
).

Definition mm_copy_forward_return_wit_1 :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i ))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : (0 <= n1)) (PreH8 : (0 <= n2)) (PreH9 : (0 <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : (0 <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (dest <= src)) (PreH14 : (mm_separated b1 n1 b2 n2 )) (PreH15 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i ))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : (0 <= n1)) (PreH8 : (0 <= n2)) (PreH9 : (0 <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : (0 <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (dest <= src)) (PreH14 : (mm_separated b1 n1 b2 n2 )) (PreH15 : (mm_access m src dest n b1 n1 b2 n2 )),
  TT && emp 
|--
  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n))))) ”
  &&  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n))))) ”
  &&  emp
).

Definition mm_copy_forward_return_wit_1_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i ))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : (0 <= n1)) (PreH8 : (0 <= n2)) (PreH9 : (0 <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : (0 <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (dest <= src)) (PreH14 : (mm_separated b1 n1 b2 n2 )) (PreH15 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))))
.

Definition mm_copy_forward_return_wit_1_split_goal_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i ))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : (0 <= n1)) (PreH8 : (0 <= n2)) (PreH9 : (0 <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : (0 <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (dest <= src)) (PreH14 : (mm_separated b1 n1 b2 n2 )) (PreH15 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))))
.

Definition mm_copy_forward_return_wit_2 :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i ))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : (0 <= n1)) (PreH8 : (0 <= n2)) (PreH9 : (0 <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : (0 <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH14 : (mm_separated b1 n1 b2 n2 )) (PreH15 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i ))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : (0 <= n1)) (PreH8 : (0 <= n2)) (PreH9 : (0 <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : (0 <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH14 : (mm_separated b1 n1 b2 n2 )) (PreH15 : (mm_access m src dest n b1 n1 b2 n2 )),
  TT && emp 
|--
  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n))))) ”
  &&  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n))))) ”
  &&  emp
).

Definition mm_copy_forward_return_wit_2_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i ))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : (0 <= n1)) (PreH8 : (0 <= n2)) (PreH9 : (0 <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : (0 <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH14 : (mm_separated b1 n1 b2 n2 )) (PreH15 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))))
.

Definition mm_copy_forward_return_wit_2_split_goal_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i ))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : (0 <= n1)) (PreH8 : (0 <= n2)) (PreH9 : (0 <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : (0 <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH14 : (mm_separated b1 n1 b2 n2 )) (PreH15 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))))
.

Definition mm_copy_forward_partial_solve_wit_1_pure :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining > 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i ))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : (0 <= n1)) (PreH8 : (0 <= n2)) (PreH9 : (0 <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : (0 <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (dest <= src)) (PreH14 : (mm_separated b1 n1 b2 n2 )) (PreH15 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ (mm_initialized (mm_snapshot (m) (src) (dest) ((n - (n - i ) ))) src_2 ) ”
  &&  “ (mm_in src_2 b1 n1 b2 n2 ) ”
  &&  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) )))))) ”
  &&  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) )))))) ”
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : (remaining >= 0)) (PreH4 : (n >= 0)) (PreH5 : (remaining > 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i ))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : (0 <= n1)) (PreH12 : (0 <= n2)) (PreH13 : (0 <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (0 <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH17 : (dest <= src)) (PreH18 : (mm_separated b1 n1 b2 n2 )) (PreH19 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) )))))) ”
  &&  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) )))))) ”
  &&  “ (mm_in src_2 b1 n1 b2 n2 ) ”
  &&  “ (mm_initialized (mm_snapshot (m) (src) (dest) ((n - (n - i ) ))) src_2 ) ”
).

Definition mm_copy_forward_partial_solve_wit_1_pure_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : (remaining >= 0)) (PreH4 : (n >= 0)) (PreH5 : (remaining > 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i ))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : (0 <= n1)) (PreH12 : (0 <= n2)) (PreH13 : (0 <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (0 <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH17 : (dest <= src)) (PreH18 : (mm_separated b1 n1 b2 n2 )) (PreH19 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) )))))) ”
.

Definition mm_copy_forward_partial_solve_wit_1_pure_split_goal_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : (remaining >= 0)) (PreH4 : (n >= 0)) (PreH5 : (remaining > 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i ))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : (0 <= n1)) (PreH12 : (0 <= n2)) (PreH13 : (0 <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (0 <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH17 : (dest <= src)) (PreH18 : (mm_separated b1 n1 b2 n2 )) (PreH19 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) )))))) ”
.

Definition mm_copy_forward_partial_solve_wit_1_pure_split_goal_3 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : (remaining >= 0)) (PreH4 : (n >= 0)) (PreH5 : (remaining > 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i ))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : (0 <= n1)) (PreH12 : (0 <= n2)) (PreH13 : (0 <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (0 <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH17 : (dest <= src)) (PreH18 : (mm_separated b1 n1 b2 n2 )) (PreH19 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ (mm_in src_2 b1 n1 b2 n2 ) ”
.

Definition mm_copy_forward_partial_solve_wit_1_pure_split_goal_4 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : (remaining >= 0)) (PreH4 : (n >= 0)) (PreH5 : (remaining > 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i ))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : (0 <= n1)) (PreH12 : (0 <= n2)) (PreH13 : (0 <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (0 <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH17 : (dest <= src)) (PreH18 : (mm_separated b1 n1 b2 n2 )) (PreH19 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ (mm_initialized (mm_snapshot (m) (src) (dest) ((n - (n - i ) ))) src_2 ) ”
.

Definition mm_copy_forward_partial_solve_wit_1_aux :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining > 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i ))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : (0 <= n1)) (PreH8 : (0 <= n2)) (PreH9 : (0 <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : (0 <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (dest <= src)) (PreH14 : (mm_separated b1 n1 b2 n2 )) (PreH15 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (mm_in src_2 b1 n1 b2 n2 ) ”
  &&  “ (mm_initialized (mm_snapshot (m) (src) (dest) ((n - remaining ))) src_2 ) ”
  &&  “ (remaining > 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (remaining = (n - i )) ”
  &&  “ (src_2 = (src + (i * sizeof(UCHAR)))) ”
  &&  “ (dest_2 = (dest + (i * sizeof(UCHAR)))) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (dest <= src) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
.

Definition mm_copy_forward_partial_solve_wit_1 := mm_copy_forward_partial_solve_wit_1_pure -> mm_copy_forward_partial_solve_wit_1_aux.

Definition mm_copy_forward_partial_solve_wit_2_pure :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining > 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i ))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : (0 <= n1)) (PreH8 : (0 <= n2)) (PreH9 : (0 <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : (0 <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH14 : (mm_separated b1 n1 b2 n2 )) (PreH15 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ (mm_initialized (mm_snapshot (m) (src) (dest) ((n - (n - i ) ))) src_2 ) ”
  &&  “ (mm_in src_2 b1 n1 b2 n2 ) ”
  &&  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) )))))) ”
  &&  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) )))))) ”
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : (remaining >= 0)) (PreH4 : (n >= 0)) (PreH5 : (remaining > 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i ))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : (0 <= n1)) (PreH12 : (0 <= n2)) (PreH13 : (0 <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (0 <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH18 : (mm_separated b1 n1 b2 n2 )) (PreH19 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) )))))) ”
  &&  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) )))))) ”
  &&  “ (mm_in src_2 b1 n1 b2 n2 ) ”
  &&  “ (mm_initialized (mm_snapshot (m) (src) (dest) ((n - (n - i ) ))) src_2 ) ”
).

Definition mm_copy_forward_partial_solve_wit_2_pure_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : (remaining >= 0)) (PreH4 : (n >= 0)) (PreH5 : (remaining > 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i ))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : (0 <= n1)) (PreH12 : (0 <= n2)) (PreH13 : (0 <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (0 <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH18 : (mm_separated b1 n1 b2 n2 )) (PreH19 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) )))))) ”
.

Definition mm_copy_forward_partial_solve_wit_2_pure_split_goal_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : (remaining >= 0)) (PreH4 : (n >= 0)) (PreH5 : (remaining > 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i ))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : (0 <= n1)) (PreH12 : (0 <= n2)) (PreH13 : (0 <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (0 <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH18 : (mm_separated b1 n1 b2 n2 )) (PreH19 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) )))))) ”
.

Definition mm_copy_forward_partial_solve_wit_2_pure_split_goal_3 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : (remaining >= 0)) (PreH4 : (n >= 0)) (PreH5 : (remaining > 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i ))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : (0 <= n1)) (PreH12 : (0 <= n2)) (PreH13 : (0 <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (0 <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH18 : (mm_separated b1 n1 b2 n2 )) (PreH19 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ (mm_in src_2 b1 n1 b2 n2 ) ”
.

Definition mm_copy_forward_partial_solve_wit_2_pure_split_goal_4 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : (remaining >= 0)) (PreH4 : (n >= 0)) (PreH5 : (remaining > 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (remaining = (n - i ))) (PreH9 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH10 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH11 : (0 <= n1)) (PreH12 : (0 <= n2)) (PreH13 : (0 <= src)) (PreH14 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (0 <= dest)) (PreH16 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH18 : (mm_separated b1 n1 b2 n2 )) (PreH19 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ (mm_initialized (mm_snapshot (m) (src) (dest) ((n - (n - i ) ))) src_2 ) ”
.

Definition mm_copy_forward_partial_solve_wit_2_aux :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining > 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (remaining = (n - i ))) (PreH5 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH6 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH7 : (0 <= n1)) (PreH8 : (0 <= n2)) (PreH9 : (0 <= src)) (PreH10 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : (0 <= dest)) (PreH12 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH14 : (mm_separated b1 n1 b2 n2 )) (PreH15 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (i)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (i)))) )
|--
  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (mm_in src_2 b1 n1 b2 n2 ) ”
  &&  “ (mm_initialized (mm_snapshot (m) (src) (dest) ((n - remaining ))) src_2 ) ”
  &&  “ (remaining > 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (remaining = (n - i )) ”
  &&  “ (src_2 = (src + (i * sizeof(UCHAR)))) ”
  &&  “ (dest_2 = (dest + (i * sizeof(UCHAR)))) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= dest) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
.

Definition mm_copy_forward_partial_solve_wit_2 := mm_copy_forward_partial_solve_wit_2_pure -> mm_copy_forward_partial_solve_wit_2_aux.

Definition mm_copy_forward_partial_solve_wit_3_pure :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i ))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : (dest <= src)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + (1 * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ (mm_in dest_2 b1 n1 b2 n2 ) ”
  &&  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) ))))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))))) ”
  &&  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) ))))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))))) ”
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((remaining - 1 ) <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : ((remaining - 1 ) >= 0)) (PreH4 : (n >= 0)) (PreH5 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i ))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : (0 <= n1)) (PreH15 : (0 <= n2)) (PreH16 : (0 <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH18 : (0 <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH20 : (dest <= src)) (PreH21 : (mm_separated b1 n1 b2 n2 )) (PreH22 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + (1 * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) ))))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))))) ”
  &&  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) ))))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))))) ”
  &&  “ (mm_in dest_2 b1 n1 b2 n2 ) ”
).

Definition mm_copy_forward_partial_solve_wit_3_pure_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((remaining - 1 ) <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : ((remaining - 1 ) >= 0)) (PreH4 : (n >= 0)) (PreH5 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i ))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : (0 <= n1)) (PreH15 : (0 <= n2)) (PreH16 : (0 <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH18 : (0 <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH20 : (dest <= src)) (PreH21 : (mm_separated b1 n1 b2 n2 )) (PreH22 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + (1 * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) ))))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))))) ”
.

Definition mm_copy_forward_partial_solve_wit_3_pure_split_goal_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((remaining - 1 ) <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : ((remaining - 1 ) >= 0)) (PreH4 : (n >= 0)) (PreH5 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i ))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : (0 <= n1)) (PreH15 : (0 <= n2)) (PreH16 : (0 <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH18 : (0 <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH20 : (dest <= src)) (PreH21 : (mm_separated b1 n1 b2 n2 )) (PreH22 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + (1 * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) ))))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))))) ”
.

Definition mm_copy_forward_partial_solve_wit_3_pure_split_goal_3 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((remaining - 1 ) <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : ((remaining - 1 ) >= 0)) (PreH4 : (n >= 0)) (PreH5 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i ))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : (0 <= n1)) (PreH15 : (0 <= n2)) (PreH16 : (0 <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH18 : (0 <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH20 : (dest <= src)) (PreH21 : (mm_separated b1 n1 b2 n2 )) (PreH22 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + (1 * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ (mm_in dest_2 b1 n1 b2 n2 ) ”
.

Definition mm_copy_forward_partial_solve_wit_3_aux :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i ))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : (dest <= src)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
|--
  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (mm_in dest_2 b1 n1 b2 n2 ) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 255) ”
  &&  “ (remaining > 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (remaining = (n - i )) ”
  &&  “ (src_2 = (src + (i * sizeof(UCHAR)))) ”
  &&  “ (dest_2 = (dest + (i * sizeof(UCHAR)))) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (dest <= src) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (((n - (remaining - 1 ) ) - 1 ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (((n - (remaining - 1 ) ) - 1 ))))) )
.

Definition mm_copy_forward_partial_solve_wit_3 := mm_copy_forward_partial_solve_wit_3_pure -> mm_copy_forward_partial_solve_wit_3_aux.

Definition mm_copy_forward_partial_solve_wit_4_pure :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i ))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + (1 * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ (mm_in dest_2 b1 n1 b2 n2 ) ”
  &&  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) ))))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))))) ”
  &&  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) ))))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))))) ”
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((remaining - 1 ) <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : ((remaining - 1 ) >= 0)) (PreH4 : (n >= 0)) (PreH5 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i ))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : (0 <= n1)) (PreH15 : (0 <= n2)) (PreH16 : (0 <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH18 : (0 <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH20 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH21 : (mm_separated b1 n1 b2 n2 )) (PreH22 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + (1 * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) ))))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))))) ”
  &&  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) ))))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))))) ”
  &&  “ (mm_in dest_2 b1 n1 b2 n2 ) ”
).

Definition mm_copy_forward_partial_solve_wit_4_pure_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((remaining - 1 ) <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : ((remaining - 1 ) >= 0)) (PreH4 : (n >= 0)) (PreH5 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i ))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : (0 <= n1)) (PreH15 : (0 <= n2)) (PreH16 : (0 <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH18 : (0 <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH20 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH21 : (mm_separated b1 n1 b2 n2 )) (PreH22 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + (1 * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) ))))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))))) ”
.

Definition mm_copy_forward_partial_solve_wit_4_pure_split_goal_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((remaining - 1 ) <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : ((remaining - 1 ) >= 0)) (PreH4 : (n >= 0)) (PreH5 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i ))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : (0 <= n1)) (PreH15 : (0 <= n2)) (PreH16 : (0 <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH18 : (0 <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH20 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH21 : (mm_separated b1 n1 b2 n2 )) (PreH22 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + (1 * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - (n - i ) ))))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (((n - ((n - i ) - 1 ) ) - 1 )))))) ”
.

Definition mm_copy_forward_partial_solve_wit_4_pure_split_goal_3 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((remaining - 1 ) <= UINT64_MAX)) (PreH2 : (n <= UINT64_MAX)) (PreH3 : ((remaining - 1 ) >= 0)) (PreH4 : (n >= 0)) (PreH5 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (remaining = (n - i ))) (PreH12 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH13 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH14 : (0 <= n1)) (PreH15 : (0 <= n2)) (PreH16 : (0 <= src)) (PreH17 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH18 : (0 <= dest)) (PreH19 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH20 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH21 : (mm_separated b1 n1 b2 n2 )) (PreH22 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + (1 * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ (mm_in dest_2 b1 n1 b2 n2 ) ”
.

Definition mm_copy_forward_partial_solve_wit_4_aux :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (i: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (remaining = (n - i ))) (PreH8 : (src_2 = (src + (i * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (i * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= dest)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) ((n - remaining ))))) )
|--
  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (mm_in dest_2 b1 n1 b2 n2 ) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ ((mm_lookup ((mm_snapshot (m) (src) (dest) ((n - remaining )))) (src_2)) = ((@Some Z) (retval))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 255) ”
  &&  “ (remaining > 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (remaining = (n - i )) ”
  &&  “ (src_2 = (src + (i * sizeof(UCHAR)))) ”
  &&  “ (dest_2 = (dest + (i * sizeof(UCHAR)))) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= dest) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (((n - (remaining - 1 ) ) - 1 ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (((n - (remaining - 1 ) ) - 1 ))))) )
.

Definition mm_copy_forward_partial_solve_wit_4 := mm_copy_forward_partial_solve_wit_4_pure -> mm_copy_forward_partial_solve_wit_4_aux.

(*----- Function mm_copy_backward -----*)

Definition mm_copy_backward_safety_wit_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (0 <= remaining)) (PreH2 : (remaining <= n)) (PreH3 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH4 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH5 : (0 <= n1)) (PreH6 : (0 <= n2)) (PreH7 : (0 <= src)) (PreH8 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH9 : (0 <= dest)) (PreH10 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : (src <= dest)) (PreH12 : (mm_separated b1 n1 b2 n2 )) (PreH13 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mm_copy_backward_safety_wit_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining > 0)) (PreH2 : (0 <= remaining)) (PreH3 : (remaining <= n)) (PreH4 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH6 : (0 <= n1)) (PreH7 : (0 <= n2)) (PreH8 : (0 <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH10 : (0 <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH12 : (src <= dest)) (PreH13 : (mm_separated b1 n1 b2 n2 )) (PreH14 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "src" ) )) # Ptr  |-> src_2)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mm_copy_backward_safety_wit_3 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining )))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : (0 <= n1)) (PreH10 : (0 <= n2)) (PreH11 : (0 <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (0 <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (src <= dest)) (PreH16 : (mm_separated b1 n1 b2 n2 )) (PreH17 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + ((-1) * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mm_copy_backward_safety_wit_4 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining )))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : (0 <= n1)) (PreH10 : (0 <= n2)) (PreH11 : (0 <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (0 <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (src <= dest)) (PreH16 : (mm_separated b1 n1 b2 n2 )) (PreH17 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + ((-1) * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> (dest_2 + ((-1) * sizeof(UCHAR))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mm_copy_backward_entail_wit_1 :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (0 <= n1)) (PreH3 : (0 <= n2)) (PreH4 : (0 <= src)) (PreH5 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH6 : (0 <= dest)) (PreH7 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH8 : (src <= dest)) (PreH9 : (mm_separated b1 n1 b2 n2 )) (PreH10 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ ((src + (n * sizeof(UCHAR))) = (src + (n * sizeof(UCHAR)))) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) = (dest + (n * sizeof(UCHAR)))) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (src <= dest) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (n * sizeof(UCHAR)))) ((dest + (n * sizeof(UCHAR)))) ((n - n ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (n * sizeof(UCHAR)))) ((dest + (n * sizeof(UCHAR)))) ((n - n ))))) )
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (0 <= n1)) (PreH3 : (0 <= n2)) (PreH4 : (0 <= src)) (PreH5 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH6 : (0 <= dest)) (PreH7 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH8 : (src <= dest)) (PreH9 : (mm_separated b1 n1 b2 n2 )) (PreH10 : (mm_access m src dest n b1 n1 b2 n2 )),
  TT && emp 
|--
  “ ((mm_cells (b1) (n1) (m)) = (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (n * sizeof(UCHAR)))) ((dest + (n * sizeof(UCHAR)))) ((n - n )))))) ”
  &&  “ ((mm_cells (b2) (n2) (m)) = (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (n * sizeof(UCHAR)))) ((dest + (n * sizeof(UCHAR)))) ((n - n )))))) ”
  &&  emp
).

Definition mm_copy_backward_entail_wit_1_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (0 <= n1)) (PreH3 : (0 <= n2)) (PreH4 : (0 <= src)) (PreH5 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH6 : (0 <= dest)) (PreH7 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH8 : (src <= dest)) (PreH9 : (mm_separated b1 n1 b2 n2 )) (PreH10 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((mm_cells (b1) (n1) (m)) = (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (n * sizeof(UCHAR)))) ((dest + (n * sizeof(UCHAR)))) ((n - n ))))))
.

Definition mm_copy_backward_entail_wit_1_split_goal_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (0 <= n1)) (PreH3 : (0 <= n2)) (PreH4 : (0 <= src)) (PreH5 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH6 : (0 <= dest)) (PreH7 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH8 : (src <= dest)) (PreH9 : (mm_separated b1 n1 b2 n2 )) (PreH10 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((mm_cells (b2) (n2) (m)) = (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (n * sizeof(UCHAR)))) ((dest + (n * sizeof(UCHAR)))) ((n - n ))))))
.

Definition mm_copy_backward_entail_wit_2 :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining )))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : (0 <= n1)) (PreH10 : (0 <= n2)) (PreH11 : (0 <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (0 <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (src <= dest)) (PreH16 : (mm_separated b1 n1 b2 n2 )) (PreH17 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_write ((mm_snapshot (m) ((src + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((dest + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((n - ((remaining - 1 ) + 1 ) )))) ((dest_2 + ((-1) * sizeof(UCHAR)))) (((@Some Z) (retval)))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_write ((mm_snapshot (m) ((src + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((dest + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((n - ((remaining - 1 ) + 1 ) )))) ((dest_2 + ((-1) * sizeof(UCHAR)))) (((@Some Z) (retval)))))) )
|--
  “ (0 <= (remaining - 1 )) ”
  &&  “ ((remaining - 1 ) <= n) ”
  &&  “ ((src_2 + ((-1) * sizeof(UCHAR))) = (src + ((remaining - 1 ) * sizeof(UCHAR)))) ”
  &&  “ ((dest_2 + ((-1) * sizeof(UCHAR))) = (dest + ((remaining - 1 ) * sizeof(UCHAR)))) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (src <= dest) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + ((remaining - 1 ) * sizeof(UCHAR)))) ((dest + ((remaining - 1 ) * sizeof(UCHAR)))) ((n - (remaining - 1 ) ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + ((remaining - 1 ) * sizeof(UCHAR)))) ((dest + ((remaining - 1 ) * sizeof(UCHAR)))) ((n - (remaining - 1 ) ))))) )
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining )))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : (0 <= n1)) (PreH10 : (0 <= n2)) (PreH11 : (0 <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (0 <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (src <= dest)) (PreH16 : (mm_separated b1 n1 b2 n2 )) (PreH17 : (mm_access m src dest n b1 n1 b2 n2 )),
  TT && emp 
|--
  “ ((dest_2 + ((-1) * sizeof(UCHAR))) = (dest + ((remaining - 1 ) * sizeof(UCHAR)))) ”
  &&  “ ((src_2 + ((-1) * sizeof(UCHAR))) = (src + ((remaining - 1 ) * sizeof(UCHAR)))) ”
  &&  “ ((mm_cells (b1) (n1) ((mm_write ((mm_snapshot (m) ((src + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((dest + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((n - ((remaining - 1 ) + 1 ) )))) ((dest_2 + ((-1) * sizeof(UCHAR)))) (((@Some Z) (retval)))))) = (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + ((remaining - 1 ) * sizeof(UCHAR)))) ((dest + ((remaining - 1 ) * sizeof(UCHAR)))) ((n - (remaining - 1 ) )))))) ”
  &&  “ ((mm_cells (b2) (n2) ((mm_write ((mm_snapshot (m) ((src + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((dest + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((n - ((remaining - 1 ) + 1 ) )))) ((dest_2 + ((-1) * sizeof(UCHAR)))) (((@Some Z) (retval)))))) = (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + ((remaining - 1 ) * sizeof(UCHAR)))) ((dest + ((remaining - 1 ) * sizeof(UCHAR)))) ((n - (remaining - 1 ) )))))) ”
  &&  emp
).

Definition mm_copy_backward_entail_wit_2_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining )))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : (0 <= n1)) (PreH10 : (0 <= n2)) (PreH11 : (0 <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (0 <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (src <= dest)) (PreH16 : (mm_separated b1 n1 b2 n2 )) (PreH17 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((dest_2 + ((-1) * sizeof(UCHAR))) = (dest + ((remaining - 1 ) * sizeof(UCHAR))))
.

Definition mm_copy_backward_entail_wit_2_split_goal_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining )))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : (0 <= n1)) (PreH10 : (0 <= n2)) (PreH11 : (0 <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (0 <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (src <= dest)) (PreH16 : (mm_separated b1 n1 b2 n2 )) (PreH17 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((src_2 + ((-1) * sizeof(UCHAR))) = (src + ((remaining - 1 ) * sizeof(UCHAR))))
.

Definition mm_copy_backward_entail_wit_2_split_goal_3 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining )))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : (0 <= n1)) (PreH10 : (0 <= n2)) (PreH11 : (0 <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (0 <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (src <= dest)) (PreH16 : (mm_separated b1 n1 b2 n2 )) (PreH17 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((mm_cells (b1) (n1) ((mm_write ((mm_snapshot (m) ((src + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((dest + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((n - ((remaining - 1 ) + 1 ) )))) ((dest_2 + ((-1) * sizeof(UCHAR)))) (((@Some Z) (retval)))))) = (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + ((remaining - 1 ) * sizeof(UCHAR)))) ((dest + ((remaining - 1 ) * sizeof(UCHAR)))) ((n - (remaining - 1 ) ))))))
.

Definition mm_copy_backward_entail_wit_2_split_goal_4 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining )))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : (0 <= n1)) (PreH10 : (0 <= n2)) (PreH11 : (0 <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (0 <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (src <= dest)) (PreH16 : (mm_separated b1 n1 b2 n2 )) (PreH17 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((mm_cells (b2) (n2) ((mm_write ((mm_snapshot (m) ((src + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((dest + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((n - ((remaining - 1 ) + 1 ) )))) ((dest_2 + ((-1) * sizeof(UCHAR)))) (((@Some Z) (retval)))))) = (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + ((remaining - 1 ) * sizeof(UCHAR)))) ((dest + ((remaining - 1 ) * sizeof(UCHAR)))) ((n - (remaining - 1 ) ))))))
.

Definition mm_copy_backward_return_wit_1 :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= 0)) (PreH2 : (0 <= remaining)) (PreH3 : (remaining <= n)) (PreH4 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH6 : (0 <= n1)) (PreH7 : (0 <= n2)) (PreH8 : (0 <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH10 : (0 <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH12 : (src <= dest)) (PreH13 : (mm_separated b1 n1 b2 n2 )) (PreH14 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
|--
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= 0)) (PreH2 : (0 <= remaining)) (PreH3 : (remaining <= n)) (PreH4 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH6 : (0 <= n1)) (PreH7 : (0 <= n2)) (PreH8 : (0 <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH10 : (0 <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH12 : (src <= dest)) (PreH13 : (mm_separated b1 n1 b2 n2 )) (PreH14 : (mm_access m src dest n b1 n1 b2 n2 )),
  TT && emp 
|--
  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src_2) (dest_2) ((n - remaining ))))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n))))) ”
  &&  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src_2) (dest_2) ((n - remaining ))))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n))))) ”
  &&  emp
).

Definition mm_copy_backward_return_wit_1_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= 0)) (PreH2 : (0 <= remaining)) (PreH3 : (remaining <= n)) (PreH4 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH6 : (0 <= n1)) (PreH7 : (0 <= n2)) (PreH8 : (0 <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH10 : (0 <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH12 : (src <= dest)) (PreH13 : (mm_separated b1 n1 b2 n2 )) (PreH14 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((mm_cells (b1) (n1) ((mm_snapshot (m) (src_2) (dest_2) ((n - remaining ))))) = (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))))
.

Definition mm_copy_backward_return_wit_1_split_goal_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining <= 0)) (PreH2 : (0 <= remaining)) (PreH3 : (remaining <= n)) (PreH4 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH6 : (0 <= n1)) (PreH7 : (0 <= n2)) (PreH8 : (0 <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH10 : (0 <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH12 : (src <= dest)) (PreH13 : (mm_separated b1 n1 b2 n2 )) (PreH14 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((mm_cells (b2) (n2) ((mm_snapshot (m) (src_2) (dest_2) ((n - remaining ))))) = (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))))
.

Definition mm_copy_backward_partial_solve_wit_1_pure :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining > 0)) (PreH2 : (0 <= remaining)) (PreH3 : (remaining <= n)) (PreH4 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH6 : (0 <= n1)) (PreH7 : (0 <= n2)) (PreH8 : (0 <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH10 : (0 <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH12 : (src <= dest)) (PreH13 : (mm_separated b1 n1 b2 n2 )) (PreH14 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + ((-1) * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
|--
  “ (mm_initialized (mm_snapshot (m) (src_2) (dest_2) ((n - remaining ))) (src_2 + ((-1) * sizeof(UCHAR))) ) ”
  &&  “ (mm_in (src_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2 ) ”
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (n <= UINT64_MAX)) (PreH2 : (remaining <= UINT64_MAX)) (PreH3 : (n >= 0)) (PreH4 : (remaining >= 0)) (PreH5 : (remaining > 0)) (PreH6 : (0 <= remaining)) (PreH7 : (remaining <= n)) (PreH8 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : (src <= dest)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + ((-1) * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
|--
  “ (mm_in (src_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2 ) ”
  &&  “ (mm_initialized (mm_snapshot (m) (src_2) (dest_2) ((n - remaining ))) (src_2 + ((-1) * sizeof(UCHAR))) ) ”
).

Definition mm_copy_backward_partial_solve_wit_1_pure_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (n <= UINT64_MAX)) (PreH2 : (remaining <= UINT64_MAX)) (PreH3 : (n >= 0)) (PreH4 : (remaining >= 0)) (PreH5 : (remaining > 0)) (PreH6 : (0 <= remaining)) (PreH7 : (remaining <= n)) (PreH8 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : (src <= dest)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + ((-1) * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
|--
  “ (mm_in (src_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2 ) ”
.

Definition mm_copy_backward_partial_solve_wit_1_pure_split_goal_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (n <= UINT64_MAX)) (PreH2 : (remaining <= UINT64_MAX)) (PreH3 : (n >= 0)) (PreH4 : (remaining >= 0)) (PreH5 : (remaining > 0)) (PreH6 : (0 <= remaining)) (PreH7 : (remaining <= n)) (PreH8 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH9 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (0 <= src)) (PreH13 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH14 : (0 <= dest)) (PreH15 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH16 : (src <= dest)) (PreH17 : (mm_separated b1 n1 b2 n2 )) (PreH18 : (mm_access m src dest n b1 n1 b2 n2 )),
  ((( &( "x" ) )) # UChar  |->_)
  **  ((( &( "remaining" ) )) # UInt64  |-> remaining)
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + ((-1) * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> dest_2)
  **  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
|--
  “ (mm_initialized (mm_snapshot (m) (src_2) (dest_2) ((n - remaining ))) (src_2 + ((-1) * sizeof(UCHAR))) ) ”
.

Definition mm_copy_backward_partial_solve_wit_1_aux :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z)  (PreH1 : (remaining > 0)) (PreH2 : (0 <= remaining)) (PreH3 : (remaining <= n)) (PreH4 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH5 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH6 : (0 <= n1)) (PreH7 : (0 <= n2)) (PreH8 : (0 <= src)) (PreH9 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH10 : (0 <= dest)) (PreH11 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH12 : (src <= dest)) (PreH13 : (mm_separated b1 n1 b2 n2 )) (PreH14 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
|--
  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (mm_in (src_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2 ) ”
  &&  “ (mm_initialized (mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))) (src_2 + ((-1) * sizeof(UCHAR))) ) ”
  &&  “ (remaining > 0) ”
  &&  “ (0 <= remaining) ”
  &&  “ (remaining <= n) ”
  &&  “ (src_2 = (src + (remaining * sizeof(UCHAR)))) ”
  &&  “ (dest_2 = (dest + (remaining * sizeof(UCHAR)))) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (src <= dest) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
.

Definition mm_copy_backward_partial_solve_wit_1 := mm_copy_backward_partial_solve_wit_1_pure -> mm_copy_backward_partial_solve_wit_1_aux.

Definition mm_copy_backward_partial_solve_wit_2_pure :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining )))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : (0 <= n1)) (PreH10 : (0 <= n2)) (PreH11 : (0 <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (0 <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (src <= dest)) (PreH16 : (mm_separated b1 n1 b2 n2 )) (PreH17 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + ((-1) * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> (dest_2 + ((-1) * sizeof(UCHAR))))
|--
  “ (mm_in (dest_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2 ) ”
  &&  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src_2) (dest_2) ((n - remaining ))))) = (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((dest + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((n - ((remaining - 1 ) + 1 ) )))))) ”
  &&  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src_2) (dest_2) ((n - remaining ))))) = (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((dest + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((n - ((remaining - 1 ) + 1 ) )))))) ”
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : (n <= UINT64_MAX)) (PreH2 : ((remaining - 1 ) <= UINT64_MAX)) (PreH3 : (n >= 0)) (PreH4 : ((remaining - 1 ) >= 0)) (PreH5 : ((mm_lookup ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining )))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Some Z) (retval)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > 0)) (PreH9 : (0 <= remaining)) (PreH10 : (remaining <= n)) (PreH11 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH12 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH13 : (0 <= n1)) (PreH14 : (0 <= n2)) (PreH15 : (0 <= src)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH17 : (0 <= dest)) (PreH18 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH19 : (src <= dest)) (PreH20 : (mm_separated b1 n1 b2 n2 )) (PreH21 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + ((-1) * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> (dest_2 + ((-1) * sizeof(UCHAR))))
|--
  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src_2) (dest_2) ((n - remaining ))))) = (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((dest + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((n - ((remaining - 1 ) + 1 ) )))))) ”
  &&  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src_2) (dest_2) ((n - remaining ))))) = (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((dest + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((n - ((remaining - 1 ) + 1 ) )))))) ”
  &&  “ (mm_in (dest_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2 ) ”
).

Definition mm_copy_backward_partial_solve_wit_2_pure_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : (n <= UINT64_MAX)) (PreH2 : ((remaining - 1 ) <= UINT64_MAX)) (PreH3 : (n >= 0)) (PreH4 : ((remaining - 1 ) >= 0)) (PreH5 : ((mm_lookup ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining )))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Some Z) (retval)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > 0)) (PreH9 : (0 <= remaining)) (PreH10 : (remaining <= n)) (PreH11 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH12 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH13 : (0 <= n1)) (PreH14 : (0 <= n2)) (PreH15 : (0 <= src)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH17 : (0 <= dest)) (PreH18 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH19 : (src <= dest)) (PreH20 : (mm_separated b1 n1 b2 n2 )) (PreH21 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + ((-1) * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> (dest_2 + ((-1) * sizeof(UCHAR))))
|--
  “ ((mm_cells (b2) (n2) ((mm_snapshot (m) (src_2) (dest_2) ((n - remaining ))))) = (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((dest + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((n - ((remaining - 1 ) + 1 ) )))))) ”
.

Definition mm_copy_backward_partial_solve_wit_2_pure_split_goal_2 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : (n <= UINT64_MAX)) (PreH2 : ((remaining - 1 ) <= UINT64_MAX)) (PreH3 : (n >= 0)) (PreH4 : ((remaining - 1 ) >= 0)) (PreH5 : ((mm_lookup ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining )))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Some Z) (retval)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > 0)) (PreH9 : (0 <= remaining)) (PreH10 : (remaining <= n)) (PreH11 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH12 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH13 : (0 <= n1)) (PreH14 : (0 <= n2)) (PreH15 : (0 <= src)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH17 : (0 <= dest)) (PreH18 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH19 : (src <= dest)) (PreH20 : (mm_separated b1 n1 b2 n2 )) (PreH21 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + ((-1) * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> (dest_2 + ((-1) * sizeof(UCHAR))))
|--
  “ ((mm_cells (b1) (n1) ((mm_snapshot (m) (src_2) (dest_2) ((n - remaining ))))) = (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((dest + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((n - ((remaining - 1 ) + 1 ) )))))) ”
.

Definition mm_copy_backward_partial_solve_wit_2_pure_split_goal_3 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : (n <= UINT64_MAX)) (PreH2 : ((remaining - 1 ) <= UINT64_MAX)) (PreH3 : (n >= 0)) (PreH4 : ((remaining - 1 ) >= 0)) (PreH5 : ((mm_lookup ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining )))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Some Z) (retval)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 255)) (PreH8 : (remaining > 0)) (PreH9 : (0 <= remaining)) (PreH10 : (remaining <= n)) (PreH11 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH12 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH13 : (0 <= n1)) (PreH14 : (0 <= n2)) (PreH15 : (0 <= src)) (PreH16 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH17 : (0 <= dest)) (PreH18 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH19 : (src <= dest)) (PreH20 : (mm_separated b1 n1 b2 n2 )) (PreH21 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  ((( &( "x" ) )) # UChar  |-> retval)
  **  ((( &( "remaining" ) )) # UInt64  |-> (remaining - 1 ))
  **  ((( &( "n" ) )) # UInt64  |-> n)
  **  ((( &( "src" ) )) # Ptr  |-> (src_2 + ((-1) * sizeof(UCHAR))))
  **  ((( &( "dest" ) )) # Ptr  |-> (dest_2 + ((-1) * sizeof(UCHAR))))
|--
  “ (mm_in (dest_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2 ) ”
.

Definition mm_copy_backward_partial_solve_wit_2_aux :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (dest: Z) (src: Z) (n: Z) (remaining: Z) (src_2: Z) (dest_2: Z) (retval: Z)  (PreH1 : ((mm_lookup ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining )))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Some Z) (retval)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 255)) (PreH4 : (remaining > 0)) (PreH5 : (0 <= remaining)) (PreH6 : (remaining <= n)) (PreH7 : (src_2 = (src + (remaining * sizeof(UCHAR))))) (PreH8 : (dest_2 = (dest + (remaining * sizeof(UCHAR))))) (PreH9 : (0 <= n1)) (PreH10 : (0 <= n2)) (PreH11 : (0 <= src)) (PreH12 : ((src + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH13 : (0 <= dest)) (PreH14 : ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX)) (PreH15 : (src <= dest)) (PreH16 : (mm_separated b1 n1 b2 n2 )) (PreH17 : (mm_access m src dest n b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining ))))) )
|--
  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (mm_in (dest_2 + ((-1) * sizeof(UCHAR))) b1 n1 b2 n2 ) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ ((mm_lookup ((mm_snapshot (m) ((src + (remaining * sizeof(UCHAR)))) ((dest + (remaining * sizeof(UCHAR)))) ((n - remaining )))) ((src_2 + ((-1) * sizeof(UCHAR))))) = ((@Some Z) (retval))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 255) ”
  &&  “ (remaining > 0) ”
  &&  “ (0 <= remaining) ”
  &&  “ (remaining <= n) ”
  &&  “ (src_2 = (src + (remaining * sizeof(UCHAR)))) ”
  &&  “ (dest_2 = (dest + (remaining * sizeof(UCHAR)))) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (src <= dest) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) ((src + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((dest + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((n - ((remaining - 1 ) + 1 ) ))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) ((src + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((dest + (((remaining - 1 ) + 1 ) * sizeof(UCHAR)))) ((n - ((remaining - 1 ) + 1 ) ))))) )
.

Definition mm_copy_backward_partial_solve_wit_2 := mm_copy_backward_partial_solve_wit_2_pure -> mm_copy_backward_partial_solve_wit_2_aux.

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


Axiom proof_of_mm_copy_forward_safety_wit_1 : mm_copy_forward_safety_wit_1.
Axiom proof_of_mm_copy_forward_safety_wit_2 : mm_copy_forward_safety_wit_2.
Axiom proof_of_mm_copy_forward_safety_wit_3 : mm_copy_forward_safety_wit_3.
Axiom proof_of_mm_copy_forward_safety_wit_4 : mm_copy_forward_safety_wit_4.
Axiom proof_of_mm_copy_forward_safety_wit_5 : mm_copy_forward_safety_wit_5.
Axiom proof_of_mm_copy_forward_safety_wit_6 : mm_copy_forward_safety_wit_6.
Axiom proof_of_mm_copy_forward_safety_wit_7 : mm_copy_forward_safety_wit_7.
Axiom proof_of_mm_copy_forward_safety_wit_8 : mm_copy_forward_safety_wit_8.
Axiom proof_of_mm_copy_forward_entail_wit_1_1 : mm_copy_forward_entail_wit_1_1.
Axiom proof_of_mm_copy_forward_entail_wit_1_2 : mm_copy_forward_entail_wit_1_2.
Axiom proof_of_mm_copy_forward_entail_wit_2_1 : mm_copy_forward_entail_wit_2_1.
Axiom proof_of_mm_copy_forward_entail_wit_2_2 : mm_copy_forward_entail_wit_2_2.
Axiom proof_of_mm_copy_forward_return_wit_1 : mm_copy_forward_return_wit_1.
Axiom proof_of_mm_copy_forward_return_wit_2 : mm_copy_forward_return_wit_2.
Axiom proof_of_mm_copy_forward_partial_solve_wit_1_pure : mm_copy_forward_partial_solve_wit_1_pure.
Axiom proof_of_mm_copy_forward_partial_solve_wit_1 : mm_copy_forward_partial_solve_wit_1.
Axiom proof_of_mm_copy_forward_partial_solve_wit_2_pure : mm_copy_forward_partial_solve_wit_2_pure.
Axiom proof_of_mm_copy_forward_partial_solve_wit_2 : mm_copy_forward_partial_solve_wit_2.
Axiom proof_of_mm_copy_forward_partial_solve_wit_3_pure : mm_copy_forward_partial_solve_wit_3_pure.
Axiom proof_of_mm_copy_forward_partial_solve_wit_3 : mm_copy_forward_partial_solve_wit_3.
Axiom proof_of_mm_copy_forward_partial_solve_wit_4_pure : mm_copy_forward_partial_solve_wit_4_pure.
Axiom proof_of_mm_copy_forward_partial_solve_wit_4 : mm_copy_forward_partial_solve_wit_4.
Axiom proof_of_mm_copy_backward_safety_wit_1 : mm_copy_backward_safety_wit_1.
Axiom proof_of_mm_copy_backward_safety_wit_2 : mm_copy_backward_safety_wit_2.
Axiom proof_of_mm_copy_backward_safety_wit_3 : mm_copy_backward_safety_wit_3.
Axiom proof_of_mm_copy_backward_safety_wit_4 : mm_copy_backward_safety_wit_4.
Axiom proof_of_mm_copy_backward_entail_wit_1 : mm_copy_backward_entail_wit_1.
Axiom proof_of_mm_copy_backward_entail_wit_2 : mm_copy_backward_entail_wit_2.
Axiom proof_of_mm_copy_backward_return_wit_1 : mm_copy_backward_return_wit_1.
Axiom proof_of_mm_copy_backward_partial_solve_wit_1_pure : mm_copy_backward_partial_solve_wit_1_pure.
Axiom proof_of_mm_copy_backward_partial_solve_wit_1 : mm_copy_backward_partial_solve_wit_1.
Axiom proof_of_mm_copy_backward_partial_solve_wit_2_pure : mm_copy_backward_partial_solve_wit_2_pure.
Axiom proof_of_mm_copy_backward_partial_solve_wit_2 : mm_copy_backward_partial_solve_wit_2.
Axiom proof_of_mm_copy_forward_default_entail_direction_spec : mm_copy_forward_default_entail_direction_spec.

End VC_Correct.
