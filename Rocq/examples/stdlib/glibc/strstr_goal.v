From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.stdlib.glibc Require Import strstr_c_program.
From SimpleC.EE.stdlib.glibc Require Import strstr_c_program_spec.
Import strstr_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.strstr_lib.
Local Open Scope sac_scope.

(*----- Function gs_read -----*)

Definition gs_read_safety_wit_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (p: Z)  (PreH1 : (p = (base + index ))) (PreH2 : (0 <= index)) (PreH3 : (index < length)) (PreH4 : (gs_bytes bytes )),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  (UCharArray.seg p (0 - index ) (length - index ) bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gs_read_entail_wit_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (p: Z)  (PreH1 : (p = (base + index ))) (PreH2 : (0 <= index)) (PreH3 : (index < length)) (PreH4 : (gs_bytes bytes )),
  (UCharArray.full base length bytes )
|--
  “ (p = (base + index )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  (UCharArray.seg p (0 - index ) (length - index ) bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (p: Z)  (PreH1 : (p = (base + index ))) (PreH2 : (0 <= index)) (PreH3 : (index < length)) (PreH4 : (gs_bytes bytes )),
  (UCharArray.full base length bytes )
|--
  (UCharArray.seg p (0 - index ) (length - index ) bytes )
).

Definition gs_read_entail_wit_1_split_goal_spatial :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (p: Z)  (PreH1 : (p = (base + index ))) (PreH2 : (0 <= index)) (PreH3 : (index < length)) (PreH4 : (gs_bytes bytes )),
  (UCharArray.full base length bytes )
|--
  (UCharArray.seg p (0 - index ) (length - index ) bytes )
.

Definition gs_read_return_wit_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (p: Z)  (PreH1 : (p = (base + index ))) (PreH2 : (0 <= index)) (PreH3 : (index < length)) (PreH4 : (gs_bytes bytes )),
  (UCharArray.seg p (0 - index ) (length - index ) bytes )
|--
  “ ((Znth (0 - (0 - index ) ) bytes 0) = ((@Znth Z) (index) (bytes) (0))) ”
  &&  “ (0 <= (Znth (0 - (0 - index ) ) bytes 0)) ”
  &&  “ ((Znth (0 - (0 - index ) ) bytes 0) < 256) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (p: Z)  (PreH1 : (p = (base + index ))) (PreH2 : (0 <= index)) (PreH3 : (index < length)) (PreH4 : (gs_bytes bytes )),
  (UCharArray.seg p (0 - index ) (length - index ) bytes )
|--
  “ ((Znth (0 - (0 - index ) ) bytes 0) < 256) ”
  &&  “ (0 <= (Znth (0 - (0 - index ) ) bytes 0)) ”
  &&  “ ((Znth (0 - (0 - index ) ) bytes 0) = ((@Znth Z) (index) (bytes) (0))) ”
  &&  (UCharArray.full base length bytes )
).

Definition gs_read_return_wit_1_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (p: Z)  (PreH1 : (p = (base + index ))) (PreH2 : (0 <= index)) (PreH3 : (index < length)) (PreH4 : (gs_bytes bytes )),
  (UCharArray.seg p (0 - index ) (length - index ) bytes )
|--
  “ ((Znth (0 - (0 - index ) ) bytes 0) < 256) ”
.

Definition gs_read_return_wit_1_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (p: Z)  (PreH1 : (p = (base + index ))) (PreH2 : (0 <= index)) (PreH3 : (index < length)) (PreH4 : (gs_bytes bytes )),
  (UCharArray.seg p (0 - index ) (length - index ) bytes )
|--
  “ (0 <= (Znth (0 - (0 - index ) ) bytes 0)) ”
.

Definition gs_read_return_wit_1_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (p: Z)  (PreH1 : (p = (base + index ))) (PreH2 : (0 <= index)) (PreH3 : (index < length)) (PreH4 : (gs_bytes bytes )),
  (UCharArray.seg p (0 - index ) (length - index ) bytes )
|--
  “ ((Znth (0 - (0 - index ) ) bytes 0) = ((@Znth Z) (index) (bytes) (0))) ”
.

Definition gs_read_return_wit_1_split_goal_spatial :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (p: Z)  (PreH1 : (p = (base + index ))) (PreH2 : (0 <= index)) (PreH3 : (index < length)) (PreH4 : (gs_bytes bytes )),
  (UCharArray.seg p (0 - index ) (length - index ) bytes )
|--
  (UCharArray.full base length bytes )
.

Definition gs_read_partial_solve_wit_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (p: Z)  (PreH1 : (p = (base + index ))) (PreH2 : (0 <= index)) (PreH3 : (index < length)) (PreH4 : (gs_bytes bytes )),
  (UCharArray.seg p (0 - index ) (length - index ) bytes )
|--
  “ (p = (base + index )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  (((p + (0 * sizeof(UCHAR)))) # UChar  |-> (Znth (0 - (0 - index ) ) bytes 0))
  **  (UCharArray.missing_i p 0 (0 - index ) (length - index ) bytes )
.

(*----- Function strstr2 -----*)

Definition strstr2_safety_wit_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ ((Z.shiftl retval 16) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl retval 16)) ”
  &&  “ (0 <= retval) ”
  &&  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ ((Z.shiftl retval 16) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl retval 16)) ”
  &&  “ (0 <= retval) ”
  &&  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
).

Definition strstr2_safety_wit_1_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ ((Z.shiftl retval 16) <= ((2^31) - 1 )) ”
.

Definition strstr2_safety_wit_1_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ ((-(2^31)) <= (Z.shiftl retval 16)) ”
.

Definition strstr2_safety_wit_1_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= retval) ”
.

Definition strstr2_safety_wit_1_split_goal_4 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (16 <= 31) ”
.

Definition strstr2_safety_wit_1_split_goal_5 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= 16) ”
.

Definition strstr2_safety_wit_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition strstr2_safety_wit_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strstr2_safety_wit_4 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 2 )),
  ((( &( "h2" ) )) # UInt  |->_)
  **  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |-> (Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2))
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strstr2_safety_wit_5 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <> h2)) (PreH2 : (ne = (base + no ))) (PreH3 : (hs = ((base + ho ) + pos ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (gs_inputs bytes length ho hl no 2 )) (PreH7 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH8 : (0 <= pos)) (PreH9 : (pos <= hl)) (PreH10 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH11 : (0 <= c)) (PreH12 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> h2)
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strstr2_safety_wit_6 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (c <> 0)) (PreH2 : (h1 <> h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 2 )) (PreH8 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> h2)
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
.

Definition strstr2_safety_wit_7 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (c <> 0)) (PreH2 : (h1 <> h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 2 )) (PreH8 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> h2)
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition strstr2_safety_wit_8 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (c <> 0)) (PreH2 : (h1 <> h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 2 )) (PreH8 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> (Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c))
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strstr2_safety_wit_9 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <> h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 2 )) (PreH8 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> h2)
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ False ”
.

Definition strstr2_safety_wit_10 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 = h2)) (PreH2 : (c = 0)) (PreH3 : (h1 <> h2)) (PreH4 : (ne = (base + no ))) (PreH5 : (hs = ((base + ho ) + pos ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )) (PreH9 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH10 : (0 <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH13 : (0 <= c)) (PreH14 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> h2)
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ False ”
.

Definition strstr2_safety_wit_11 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 2 )) (PreH8 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> h2)
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition strstr2_safety_wit_12 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <> h2)) (PreH2 : (c = 0)) (PreH3 : (h1 <> h2)) (PreH4 : (ne = (base + no ))) (PreH5 : (hs = ((base + ho ) + pos ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )) (PreH9 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH10 : (0 <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH13 : (0 <= c)) (PreH14 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> h2)
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strstr2_entail_wit_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((@Znth Z) (ho) (bytes) (0)))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho ))) (PreH11 : (ne = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
|--
  EX (pos: Z) ,
  “ (ne = (base + no )) ”
  &&  “ (hs = ((base + ho ) + pos )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no 2 ) ”
  &&  “ (gs_short bytes ho hl no 2 pos (Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) 0 ) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= hl) ”
  &&  “ (retval_3 = ((@Znth Z) ((ho + pos )) (bytes) (0))) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 < 256) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((@Znth Z) (ho) (bytes) (0)))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho ))) (PreH11 : (ne = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no 2 )),
  TT && emp 
|--
  EX (pos: Z) ,
  “ ((base + ho ) = ((base + ho ) + pos )) ”
  &&  “ (gs_short bytes ho hl no 2 pos (Z.lor (unsigned_last_nbits ((Z.shiftl ((@Znth Z) (no) (bytes) (0)) 16)) (32)) ((@Znth Z) ((no + 1 )) (bytes) (0))) 0 ) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= hl) ”
  &&  “ (((@Znth Z) (ho) (bytes) (0)) = ((@Znth Z) ((ho + pos )) (bytes) (0))) ”
  &&  emp
).

Definition strstr2_entail_wit_2 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (c <> 0)) (PreH5 : (h1 <> h2)) (PreH6 : (ne = (base + no ))) (PreH7 : (hs = ((base + ho ) + pos ))) (PreH8 : (0 < base)) (PreH9 : ((base + length ) <= UINT_MAX)) (PreH10 : (gs_inputs bytes length ho hl no 2 )) (PreH11 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH12 : (0 <= pos)) (PreH13 : (pos <= hl)) (PreH14 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH15 : (0 <= c)) (PreH16 : (c < 256)),
  (UCharArray.full base length bytes )
|--
  EX (pos_2: Z) ,
  “ (ne = (base + no )) ”
  &&  “ ((hs + (1 * sizeof(UCHAR))) = ((base + ho ) + pos_2 )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no 2 ) ”
  &&  “ (gs_short bytes ho hl no 2 pos_2 h1 (Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) ) ”
  &&  “ (0 <= pos_2) ”
  &&  “ (pos_2 <= hl) ”
  &&  “ (retval = ((@Znth Z) ((ho + pos_2 )) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (c <> 0)) (PreH5 : (h1 <> h2)) (PreH6 : (ne = (base + no ))) (PreH7 : (hs = ((base + ho ) + pos ))) (PreH8 : (0 < base)) (PreH9 : ((base + length ) <= UINT_MAX)) (PreH10 : (gs_inputs bytes length ho hl no 2 )) (PreH11 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH12 : (0 <= pos)) (PreH13 : (pos <= hl)) (PreH14 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH15 : (0 <= c)) (PreH16 : (c < 256)),
  TT && emp 
|--
  EX (pos_2: Z) ,
  “ ((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) = ((base + ho ) + pos_2 )) ”
  &&  “ (gs_short bytes ho hl no 2 pos_2 h1 (Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) ((@Znth Z) ((ho + pos )) (bytes) (0))) ) ”
  &&  “ (0 <= pos_2) ”
  &&  “ (pos_2 <= hl) ”
  &&  “ (((@Znth Z) (((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) (bytes) (0)) = ((@Znth Z) ((ho + pos_2 )) (bytes) (0))) ”
  &&  emp
).

Definition strstr2_return_wit_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 2 )) (PreH8 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  (UCharArray.full base length bytes )
|--
  “ (hp_result bytes base ho hl no 2 (hs + ((-2) * sizeof(CHAR))) ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 2 )) (PreH8 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  TT && emp 
|--
  “ (hp_result bytes base ho hl no 2 (((base + ho ) + pos ) + ((-2) * sizeof(CHAR))) ) ”
  &&  emp
).

Definition strstr2_return_wit_1_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 2 )) (PreH8 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  (hp_result bytes base ho hl no 2 (((base + ho ) + pos ) + ((-2) * sizeof(CHAR))) )
.

Definition strstr2_return_wit_2 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <> h2)) (PreH2 : (c = 0)) (PreH3 : (h1 <> h2)) (PreH4 : (ne = (base + no ))) (PreH5 : (hs = ((base + ho ) + pos ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )) (PreH9 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH10 : (0 <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH13 : (0 <= c)) (PreH14 : (c < 256)),
  (UCharArray.full base length bytes )
|--
  “ (hp_result bytes base ho hl no 2 0 ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <> h2)) (PreH2 : (c = 0)) (PreH3 : (h1 <> h2)) (PreH4 : (ne = (base + no ))) (PreH5 : (hs = ((base + ho ) + pos ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )) (PreH9 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH10 : (0 <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH13 : (0 <= c)) (PreH14 : (c < 256)),
  TT && emp 
|--
  “ (hp_result bytes base ho hl no 2 0 ) ”
  &&  emp
).

Definition strstr2_return_wit_2_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <> h2)) (PreH2 : (c = 0)) (PreH3 : (h1 <> h2)) (PreH4 : (ne = (base + no ))) (PreH5 : (hs = ((base + ho ) + pos ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )) (PreH9 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH10 : (0 <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH13 : (0 <= c)) (PreH14 : (c < 256)),
  (hp_result bytes base ho hl no 2 0 )
.

Definition strstr2_partial_solve_wit_1_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no 2 )),
  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  (UCharArray.full base length bytes )
|--
  “ (gs_bytes bytes ) ”
  &&  “ (no < length) ”
  &&  “ (0 <= no) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no 2 )),
  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= no) ”
  &&  “ (no < length) ”
  &&  “ (gs_bytes bytes ) ”
).

Definition strstr2_partial_solve_wit_1_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no 2 )),
  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= no) ”
.

Definition strstr2_partial_solve_wit_1_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no 2 )),
  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  (UCharArray.full base length bytes )
|--
  “ (no < length) ”
.

Definition strstr2_partial_solve_wit_1_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no 2 )),
  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  (UCharArray.full base length bytes )
|--
  “ (gs_bytes bytes ) ”
.

Definition strstr2_partial_solve_wit_1_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
|--
  “ (ne = (base + no )) ”
  &&  “ (0 <= no) ”
  &&  “ (no < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  “ (hs = (base + ho )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no 2 ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr2_partial_solve_wit_1 := strstr2_partial_solve_wit_1_pure -> strstr2_partial_solve_wit_1_aux.

Definition strstr2_partial_solve_wit_2_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (gs_bytes bytes ) ”
  &&  “ ((no + 1 ) < length) ”
  &&  “ (0 <= (no + 1 )) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= (no + 1 )) ”
  &&  “ ((no + 1 ) < length) ”
  &&  “ (gs_bytes bytes ) ”
).

Definition strstr2_partial_solve_wit_2_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= (no + 1 )) ”
.

Definition strstr2_partial_solve_wit_2_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ ((no + 1 ) < length) ”
.

Definition strstr2_partial_solve_wit_2_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (gs_bytes bytes ) ”
.

Definition strstr2_partial_solve_wit_2_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
|--
  “ ((ne + (1 * sizeof(UCHAR))) = (base + (no + 1 ) )) ”
  &&  “ (0 <= (no + 1 )) ”
  &&  “ ((no + 1 ) < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  “ (retval = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (hs = (base + ho )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no 2 ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr2_partial_solve_wit_2 := strstr2_partial_solve_wit_2_pure -> strstr2_partial_solve_wit_2_aux.

Definition strstr2_partial_solve_wit_3_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 2 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "h2" ) )) # UInt  |-> 0)
  **  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |-> (Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2))
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (gs_bytes bytes ) ”
  &&  “ (ho < length) ”
  &&  “ (0 <= ho) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) <= UINT_MAX)) (PreH2 : (0 <= UINT_MAX)) (PreH3 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) >= 0)) (PreH4 : (0 >= 0)) (PreH5 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 256)) (PreH8 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH9 : (0 <= retval)) (PreH10 : (retval < 256)) (PreH11 : (hs = (base + ho ))) (PreH12 : (ne = (base + no ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (gs_inputs bytes length ho hl no 2 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "h2" ) )) # UInt  |-> 0)
  **  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |-> (Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2))
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= ho) ”
  &&  “ (ho < length) ”
  &&  “ (gs_bytes bytes ) ”
).

Definition strstr2_partial_solve_wit_3_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) <= UINT_MAX)) (PreH2 : (0 <= UINT_MAX)) (PreH3 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) >= 0)) (PreH4 : (0 >= 0)) (PreH5 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 256)) (PreH8 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH9 : (0 <= retval)) (PreH10 : (retval < 256)) (PreH11 : (hs = (base + ho ))) (PreH12 : (ne = (base + no ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (gs_inputs bytes length ho hl no 2 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "h2" ) )) # UInt  |-> 0)
  **  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |-> (Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2))
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= ho) ”
.

Definition strstr2_partial_solve_wit_3_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) <= UINT_MAX)) (PreH2 : (0 <= UINT_MAX)) (PreH3 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) >= 0)) (PreH4 : (0 >= 0)) (PreH5 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 256)) (PreH8 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH9 : (0 <= retval)) (PreH10 : (retval < 256)) (PreH11 : (hs = (base + ho ))) (PreH12 : (ne = (base + no ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (gs_inputs bytes length ho hl no 2 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "h2" ) )) # UInt  |-> 0)
  **  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |-> (Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2))
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (ho < length) ”
.

Definition strstr2_partial_solve_wit_3_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) <= UINT_MAX)) (PreH2 : (0 <= UINT_MAX)) (PreH3 : ((Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2) >= 0)) (PreH4 : (0 >= 0)) (PreH5 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 256)) (PreH8 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH9 : (0 <= retval)) (PreH10 : (retval < 256)) (PreH11 : (hs = (base + ho ))) (PreH12 : (ne = (base + no ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (gs_inputs bytes length ho hl no 2 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "h2" ) )) # UInt  |-> 0)
  **  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |-> (Z.lor (unsigned_last_nbits ((Z.shiftl retval 16)) (32)) retval_2))
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (gs_bytes bytes ) ”
.

Definition strstr2_partial_solve_wit_3_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 2 )),
  (UCharArray.full base length bytes )
|--
  “ (hs = (base + ho )) ”
  &&  “ (0 <= ho) ”
  &&  “ (ho < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  “ (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 256) ”
  &&  “ (retval = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (hs = (base + ho )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no 2 ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr2_partial_solve_wit_3 := strstr2_partial_solve_wit_3_pure -> strstr2_partial_solve_wit_3_aux.

Definition strstr2_partial_solve_wit_4_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (c <> 0)) (PreH2 : (h1 <> h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 2 )) (PreH8 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> (hs + (1 * sizeof(UCHAR))))
  **  ((( &( "h2" ) )) # UInt  |-> (Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c))
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (gs_bytes bytes ) ”
  &&  “ (((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ”
  &&  “ (0 <= ((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) <= UINT_MAX)) (PreH3 : (h1 >= 0)) (PreH4 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) >= 0)) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c <> 0)) (PreH8 : (h1 <> h2)) (PreH9 : (ne = (base + no ))) (PreH10 : (hs = ((base + ho ) + pos ))) (PreH11 : (0 < base)) (PreH12 : ((base + length ) <= UINT_MAX)) (PreH13 : (gs_inputs bytes length ho hl no 2 )) (PreH14 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH15 : (0 <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH18 : (0 <= c)) (PreH19 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> (hs + (1 * sizeof(UCHAR))))
  **  ((( &( "h2" ) )) # UInt  |-> (Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c))
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= ((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ”
  &&  “ (gs_bytes bytes ) ”
).

Definition strstr2_partial_solve_wit_4_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) <= UINT_MAX)) (PreH3 : (h1 >= 0)) (PreH4 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) >= 0)) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c <> 0)) (PreH8 : (h1 <> h2)) (PreH9 : (ne = (base + no ))) (PreH10 : (hs = ((base + ho ) + pos ))) (PreH11 : (0 < base)) (PreH12 : ((base + length ) <= UINT_MAX)) (PreH13 : (gs_inputs bytes length ho hl no 2 )) (PreH14 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH15 : (0 <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH18 : (0 <= c)) (PreH19 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> (hs + (1 * sizeof(UCHAR))))
  **  ((( &( "h2" ) )) # UInt  |-> (Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c))
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= ((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ”
.

Definition strstr2_partial_solve_wit_4_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) <= UINT_MAX)) (PreH3 : (h1 >= 0)) (PreH4 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) >= 0)) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c <> 0)) (PreH8 : (h1 <> h2)) (PreH9 : (ne = (base + no ))) (PreH10 : (hs = ((base + ho ) + pos ))) (PreH11 : (0 < base)) (PreH12 : ((base + length ) <= UINT_MAX)) (PreH13 : (gs_inputs bytes length ho hl no 2 )) (PreH14 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH15 : (0 <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH18 : (0 <= c)) (PreH19 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> (hs + (1 * sizeof(UCHAR))))
  **  ((( &( "h2" ) )) # UInt  |-> (Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c))
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ”
.

Definition strstr2_partial_solve_wit_4_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) <= UINT_MAX)) (PreH3 : (h1 >= 0)) (PreH4 : ((Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c) >= 0)) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c <> 0)) (PreH8 : (h1 <> h2)) (PreH9 : (ne = (base + no ))) (PreH10 : (hs = ((base + ho ) + pos ))) (PreH11 : (0 < base)) (PreH12 : ((base + length ) <= UINT_MAX)) (PreH13 : (gs_inputs bytes length ho hl no 2 )) (PreH14 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH15 : (0 <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH18 : (0 <= c)) (PreH19 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> (hs + (1 * sizeof(UCHAR))))
  **  ((( &( "h2" ) )) # UInt  |-> (Z.lor (unsigned_last_nbits ((Z.shiftl h2 16)) (32)) c))
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (gs_bytes bytes ) ”
.

Definition strstr2_partial_solve_wit_4_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (c <> 0)) (PreH2 : (h1 <> h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 2 )) (PreH8 : (gs_short bytes ho hl no 2 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  (UCharArray.full base length bytes )
|--
  “ ((hs + (1 * sizeof(UCHAR))) = (base + ((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) )) ”
  &&  “ (0 <= ((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  “ (c <> 0) ”
  &&  “ (h1 <> h2) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (hs = ((base + ho ) + pos )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no 2 ) ”
  &&  “ (gs_short bytes ho hl no 2 pos h1 h2 ) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= hl) ”
  &&  “ (c = ((@Znth Z) ((ho + pos )) (bytes) (0))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 256) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr2_partial_solve_wit_4 := strstr2_partial_solve_wit_4_pure -> strstr2_partial_solve_wit_4_aux.

(*----- Function strstr3 -----*)

Definition strstr3_safety_wit_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho ))) (PreH11 : (ne = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ ((Z.shiftl retval_3 8) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl retval_3 8)) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (8 <= 31) ”
  &&  “ (0 <= 8) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho ))) (PreH11 : (ne = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ ((Z.shiftl retval_3 8) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl retval_3 8)) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (8 <= 31) ”
  &&  “ (0 <= 8) ”
).

Definition strstr3_safety_wit_1_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho ))) (PreH11 : (ne = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ ((Z.shiftl retval_3 8) <= ((2^31) - 1 )) ”
.

Definition strstr3_safety_wit_1_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho ))) (PreH11 : (ne = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ ((-(2^31)) <= (Z.shiftl retval_3 8)) ”
.

Definition strstr3_safety_wit_1_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho ))) (PreH11 : (ne = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= retval_3) ”
.

Definition strstr3_safety_wit_1_split_goal_4 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho ))) (PreH11 : (ne = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (8 <= 31) ”
.

Definition strstr3_safety_wit_1_split_goal_5 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho ))) (PreH11 : (ne = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= 8) ”
.

Definition strstr3_safety_wit_2 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ ((Z.shiftl retval_2 16) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl retval_2 16)) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ ((Z.shiftl retval_2 16) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl retval_2 16)) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
).

Definition strstr3_safety_wit_2_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ ((Z.shiftl retval_2 16) <= ((2^31) - 1 )) ”
.

Definition strstr3_safety_wit_2_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ ((-(2^31)) <= (Z.shiftl retval_2 16)) ”
.

Definition strstr3_safety_wit_2_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= retval_2) ”
.

Definition strstr3_safety_wit_2_split_goal_4 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (16 <= 31) ”
.

Definition strstr3_safety_wit_2_split_goal_5 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= 16) ”
.

Definition strstr3_safety_wit_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (24 <= 31) ”
  &&  “ (0 <= 24) ”
.

Definition strstr3_safety_wit_4 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (24 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 24) ”
.

Definition strstr3_safety_wit_5 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strstr3_safety_wit_6 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition strstr3_safety_wit_7 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition strstr3_safety_wit_8 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho ))) (PreH11 : (ne = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition strstr3_safety_wit_9 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho ))) (PreH11 : (ne = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no 3 )),
  ((( &( "h2" ) )) # UInt  |->_)
  **  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |-> (Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))))
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strstr3_safety_wit_10 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <> h2)) (PreH2 : (ne = (base + no ))) (PreH3 : (hs = ((base + ho ) + pos ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (gs_inputs bytes length ho hl no 3 )) (PreH7 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH8 : (0 <= pos)) (PreH9 : (pos <= hl)) (PreH10 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH11 : (0 <= c)) (PreH12 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> h2)
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strstr3_safety_wit_11 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (c <> 0)) (PreH2 : (h1 <> h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 3 )) (PreH8 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> h2)
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (8 <= 31) ”
  &&  “ (0 <= 8) ”
.

Definition strstr3_safety_wit_12 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (c <> 0)) (PreH2 : (h1 <> h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 3 )) (PreH8 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> h2)
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition strstr3_safety_wit_13 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (c <> 0)) (PreH2 : (h1 <> h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 3 )) (PreH8 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> (unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)))
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strstr3_safety_wit_14 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <> h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 3 )) (PreH8 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> h2)
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ False ”
.

Definition strstr3_safety_wit_15 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 = h2)) (PreH2 : (c = 0)) (PreH3 : (h1 <> h2)) (PreH4 : (ne = (base + no ))) (PreH5 : (hs = ((base + ho ) + pos ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 3 )) (PreH9 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH10 : (0 <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH13 : (0 <= c)) (PreH14 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> h2)
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ False ”
.

Definition strstr3_safety_wit_16 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 3 )) (PreH8 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> h2)
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition strstr3_safety_wit_17 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <> h2)) (PreH2 : (c = 0)) (PreH3 : (h1 <> h2)) (PreH4 : (ne = (base + no ))) (PreH5 : (hs = ((base + ho ) + pos ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 3 )) (PreH9 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH10 : (0 <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH13 : (0 <= c)) (PreH14 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "h2" ) )) # UInt  |-> h2)
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strstr3_entail_wit_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 = ((@Znth Z) (ho) (bytes) (0)))) (PreH2 : (0 <= retval_4)) (PreH3 : (retval_4 < 256)) (PreH4 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH8 : (0 <= retval_2)) (PreH9 : (retval_2 < 256)) (PreH10 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 256)) (PreH13 : (hs = (base + ho ))) (PreH14 : (ne = (base + no ))) (PreH15 : (0 < base)) (PreH16 : ((base + length ) <= UINT_MAX)) (PreH17 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
|--
  EX (pos: Z) ,
  “ (ne = (base + no )) ”
  &&  “ (hs = ((base + ho ) + pos )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no 3 ) ”
  &&  “ (gs_short bytes ho hl no 3 pos (Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) 0 ) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= hl) ”
  &&  “ (retval_4 = ((@Znth Z) ((ho + pos )) (bytes) (0))) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (retval_4 < 256) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 = ((@Znth Z) (ho) (bytes) (0)))) (PreH2 : (0 <= retval_4)) (PreH3 : (retval_4 < 256)) (PreH4 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH8 : (0 <= retval_2)) (PreH9 : (retval_2 < 256)) (PreH10 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 256)) (PreH13 : (hs = (base + ho ))) (PreH14 : (ne = (base + no ))) (PreH15 : (0 < base)) (PreH16 : ((base + length ) <= UINT_MAX)) (PreH17 : (gs_inputs bytes length ho hl no 3 )),
  TT && emp 
|--
  EX (pos: Z) ,
  “ ((base + ho ) = ((base + ho ) + pos )) ”
  &&  “ (gs_short bytes ho hl no 3 pos (Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl ((@Znth Z) (no) (bytes) (0)) 24)) (32)) (unsigned_last_nbits ((Z.shiftl ((@Znth Z) ((no + 1 )) (bytes) (0)) 16)) (32))) (unsigned_last_nbits ((Z.shiftl ((@Znth Z) ((no + 2 )) (bytes) (0)) 8)) (32))) 0 ) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= hl) ”
  &&  “ (((@Znth Z) (ho) (bytes) (0)) = ((@Znth Z) ((ho + pos )) (bytes) (0))) ”
  &&  emp
).

Definition strstr3_entail_wit_2 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (c <> 0)) (PreH5 : (h1 <> h2)) (PreH6 : (ne = (base + no ))) (PreH7 : (hs = ((base + ho ) + pos ))) (PreH8 : (0 < base)) (PreH9 : ((base + length ) <= UINT_MAX)) (PreH10 : (gs_inputs bytes length ho hl no 3 )) (PreH11 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH12 : (0 <= pos)) (PreH13 : (pos <= hl)) (PreH14 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH15 : (0 <= c)) (PreH16 : (c < 256)),
  (UCharArray.full base length bytes )
|--
  EX (pos_2: Z) ,
  “ (ne = (base + no )) ”
  &&  “ ((hs + (1 * sizeof(UCHAR))) = ((base + ho ) + pos_2 )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no 3 ) ”
  &&  “ (gs_short bytes ho hl no 3 pos_2 h1 (unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) ) ”
  &&  “ (0 <= pos_2) ”
  &&  “ (pos_2 <= hl) ”
  &&  “ (retval = ((@Znth Z) ((ho + pos_2 )) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (c <> 0)) (PreH5 : (h1 <> h2)) (PreH6 : (ne = (base + no ))) (PreH7 : (hs = ((base + ho ) + pos ))) (PreH8 : (0 < base)) (PreH9 : ((base + length ) <= UINT_MAX)) (PreH10 : (gs_inputs bytes length ho hl no 3 )) (PreH11 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH12 : (0 <= pos)) (PreH13 : (pos <= hl)) (PreH14 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH15 : (0 <= c)) (PreH16 : (c < 256)),
  TT && emp 
|--
  EX (pos_2: Z) ,
  “ ((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) = ((base + ho ) + pos_2 )) ”
  &&  “ (gs_short bytes ho hl no 3 pos_2 h1 (unsigned_last_nbits ((Z.shiftl (Z.lor h2 ((@Znth Z) ((ho + pos )) (bytes) (0))) 8)) (32)) ) ”
  &&  “ (0 <= pos_2) ”
  &&  “ (pos_2 <= hl) ”
  &&  “ (((@Znth Z) (((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) (bytes) (0)) = ((@Znth Z) ((ho + pos_2 )) (bytes) (0))) ”
  &&  emp
).

Definition strstr3_return_wit_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 3 )) (PreH8 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  (UCharArray.full base length bytes )
|--
  “ (hp_result bytes base ho hl no 3 (hs + ((-3) * sizeof(CHAR))) ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 3 )) (PreH8 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  TT && emp 
|--
  “ (hp_result bytes base ho hl no 3 (((base + ho ) + pos ) + ((-3) * sizeof(CHAR))) ) ”
  &&  emp
).

Definition strstr3_return_wit_1_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 = h2)) (PreH2 : (h1 = h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 3 )) (PreH8 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  (hp_result bytes base ho hl no 3 (((base + ho ) + pos ) + ((-3) * sizeof(CHAR))) )
.

Definition strstr3_return_wit_2 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <> h2)) (PreH2 : (c = 0)) (PreH3 : (h1 <> h2)) (PreH4 : (ne = (base + no ))) (PreH5 : (hs = ((base + ho ) + pos ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 3 )) (PreH9 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH10 : (0 <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH13 : (0 <= c)) (PreH14 : (c < 256)),
  (UCharArray.full base length bytes )
|--
  “ (hp_result bytes base ho hl no 3 0 ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <> h2)) (PreH2 : (c = 0)) (PreH3 : (h1 <> h2)) (PreH4 : (ne = (base + no ))) (PreH5 : (hs = ((base + ho ) + pos ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 3 )) (PreH9 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH10 : (0 <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH13 : (0 <= c)) (PreH14 : (c < 256)),
  TT && emp 
|--
  “ (hp_result bytes base ho hl no 3 0 ) ”
  &&  emp
).

Definition strstr3_return_wit_2_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <> h2)) (PreH2 : (c = 0)) (PreH3 : (h1 <> h2)) (PreH4 : (ne = (base + no ))) (PreH5 : (hs = ((base + ho ) + pos ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 3 )) (PreH9 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH10 : (0 <= pos)) (PreH11 : (pos <= hl)) (PreH12 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH13 : (0 <= c)) (PreH14 : (c < 256)),
  (hp_result bytes base ho hl no 3 0 )
.

Definition strstr3_partial_solve_wit_1_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no 3 )),
  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  (UCharArray.full base length bytes )
|--
  “ (gs_bytes bytes ) ”
  &&  “ (no < length) ”
  &&  “ (0 <= no) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no 3 )),
  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= no) ”
  &&  “ (no < length) ”
  &&  “ (gs_bytes bytes ) ”
).

Definition strstr3_partial_solve_wit_1_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no 3 )),
  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= no) ”
.

Definition strstr3_partial_solve_wit_1_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no 3 )),
  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  (UCharArray.full base length bytes )
|--
  “ (no < length) ”
.

Definition strstr3_partial_solve_wit_1_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no 3 )),
  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  (UCharArray.full base length bytes )
|--
  “ (gs_bytes bytes ) ”
.

Definition strstr3_partial_solve_wit_1_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
|--
  “ (ne = (base + no )) ”
  &&  “ (0 <= no) ”
  &&  “ (no < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  “ (hs = (base + ho )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no 3 ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr3_partial_solve_wit_1 := strstr3_partial_solve_wit_1_pure -> strstr3_partial_solve_wit_1_aux.

Definition strstr3_partial_solve_wit_2_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (gs_bytes bytes ) ”
  &&  “ ((no + 1 ) < length) ”
  &&  “ (0 <= (no + 1 )) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= (no + 1 )) ”
  &&  “ ((no + 1 ) < length) ”
  &&  “ (gs_bytes bytes ) ”
).

Definition strstr3_partial_solve_wit_2_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= (no + 1 )) ”
.

Definition strstr3_partial_solve_wit_2_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ ((no + 1 ) < length) ”
.

Definition strstr3_partial_solve_wit_2_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (gs_bytes bytes ) ”
.

Definition strstr3_partial_solve_wit_2_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (hs = (base + ho ))) (PreH5 : (ne = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
|--
  “ ((ne + (1 * sizeof(UCHAR))) = (base + (no + 1 ) )) ”
  &&  “ (0 <= (no + 1 )) ”
  &&  “ ((no + 1 ) < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  “ (retval = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (hs = (base + ho )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no 3 ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr3_partial_solve_wit_2 := strstr3_partial_solve_wit_2_pure -> strstr3_partial_solve_wit_2_aux.

Definition strstr3_partial_solve_wit_3_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (gs_bytes bytes ) ”
  &&  “ ((no + 2 ) < length) ”
  &&  “ (0 <= (no + 2 )) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= (no + 2 )) ”
  &&  “ ((no + 2 ) < length) ”
  &&  “ (gs_bytes bytes ) ”
).

Definition strstr3_partial_solve_wit_3_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= (no + 2 )) ”
.

Definition strstr3_partial_solve_wit_3_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ ((no + 2 ) < length) ”
.

Definition strstr3_partial_solve_wit_3_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |->_)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (gs_bytes bytes ) ”
.

Definition strstr3_partial_solve_wit_3_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (hs = (base + ho ))) (PreH8 : (ne = (base + no ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
|--
  “ ((ne + (2 * sizeof(UCHAR))) = (base + (no + 2 ) )) ”
  &&  “ (0 <= (no + 2 )) ”
  &&  “ ((no + 2 ) < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  “ (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 256) ”
  &&  “ (retval = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (hs = (base + ho )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no 3 ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr3_partial_solve_wit_3 := strstr3_partial_solve_wit_3_pure -> strstr3_partial_solve_wit_3_aux.

Definition strstr3_partial_solve_wit_4_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho ))) (PreH11 : (ne = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no 3 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "h2" ) )) # UInt  |-> 0)
  **  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |-> (Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))))
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (gs_bytes bytes ) ”
  &&  “ (ho < length) ”
  &&  “ (0 <= ho) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) <= UINT_MAX)) (PreH2 : (0 <= UINT_MAX)) (PreH3 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) >= 0)) (PreH4 : (0 >= 0)) (PreH5 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH6 : (0 <= retval_3)) (PreH7 : (retval_3 < 256)) (PreH8 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH12 : (0 <= retval)) (PreH13 : (retval < 256)) (PreH14 : (hs = (base + ho ))) (PreH15 : (ne = (base + no ))) (PreH16 : (0 < base)) (PreH17 : ((base + length ) <= UINT_MAX)) (PreH18 : (gs_inputs bytes length ho hl no 3 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "h2" ) )) # UInt  |-> 0)
  **  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |-> (Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))))
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= ho) ”
  &&  “ (ho < length) ”
  &&  “ (gs_bytes bytes ) ”
).

Definition strstr3_partial_solve_wit_4_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) <= UINT_MAX)) (PreH2 : (0 <= UINT_MAX)) (PreH3 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) >= 0)) (PreH4 : (0 >= 0)) (PreH5 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH6 : (0 <= retval_3)) (PreH7 : (retval_3 < 256)) (PreH8 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH12 : (0 <= retval)) (PreH13 : (retval < 256)) (PreH14 : (hs = (base + ho ))) (PreH15 : (ne = (base + no ))) (PreH16 : (0 < base)) (PreH17 : ((base + length ) <= UINT_MAX)) (PreH18 : (gs_inputs bytes length ho hl no 3 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "h2" ) )) # UInt  |-> 0)
  **  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |-> (Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))))
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (0 <= ho) ”
.

Definition strstr3_partial_solve_wit_4_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) <= UINT_MAX)) (PreH2 : (0 <= UINT_MAX)) (PreH3 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) >= 0)) (PreH4 : (0 >= 0)) (PreH5 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH6 : (0 <= retval_3)) (PreH7 : (retval_3 < 256)) (PreH8 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH12 : (0 <= retval)) (PreH13 : (retval < 256)) (PreH14 : (hs = (base + ho ))) (PreH15 : (ne = (base + no ))) (PreH16 : (0 < base)) (PreH17 : ((base + length ) <= UINT_MAX)) (PreH18 : (gs_inputs bytes length ho hl no 3 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "h2" ) )) # UInt  |-> 0)
  **  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |-> (Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))))
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (ho < length) ”
.

Definition strstr3_partial_solve_wit_4_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) <= UINT_MAX)) (PreH2 : (0 <= UINT_MAX)) (PreH3 : ((Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))) >= 0)) (PreH4 : (0 >= 0)) (PreH5 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH6 : (0 <= retval_3)) (PreH7 : (retval_3 < 256)) (PreH8 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH12 : (0 <= retval)) (PreH13 : (retval < 256)) (PreH14 : (hs = (base + ho ))) (PreH15 : (ne = (base + no ))) (PreH16 : (0 < base)) (PreH17 : ((base + length ) <= UINT_MAX)) (PreH18 : (gs_inputs bytes length ho hl no 3 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "h2" ) )) # UInt  |-> 0)
  **  (UCharArray.full base length bytes )
  **  ((( &( "h1" ) )) # UInt  |-> (Z.lor (Z.lor (unsigned_last_nbits ((Z.shiftl retval 24)) (32)) (unsigned_last_nbits ((Z.shiftl retval_2 16)) (32))) (unsigned_last_nbits ((Z.shiftl retval_3 8)) (32))))
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
|--
  “ (gs_bytes bytes ) ”
.

Definition strstr3_partial_solve_wit_4_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (ne: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < 256)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (hs = (base + ho ))) (PreH11 : (ne = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no 3 )),
  (UCharArray.full base length bytes )
|--
  “ (hs = (base + ho )) ”
  &&  “ (0 <= ho) ”
  &&  “ (ho < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  “ (retval_3 = ((@Znth Z) ((no + 2 )) (bytes) (0))) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 < 256) ”
  &&  “ (retval_2 = ((@Znth Z) ((no + 1 )) (bytes) (0))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 256) ”
  &&  “ (retval = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (hs = (base + ho )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no 3 ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr3_partial_solve_wit_4 := strstr3_partial_solve_wit_4_pure -> strstr3_partial_solve_wit_4_aux.

Definition strstr3_partial_solve_wit_5_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (c <> 0)) (PreH2 : (h1 <> h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 3 )) (PreH8 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> (hs + (1 * sizeof(UCHAR))))
  **  ((( &( "h2" ) )) # UInt  |-> (unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)))
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (gs_bytes bytes ) ”
  &&  “ (((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ”
  &&  “ (0 <= ((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) <= UINT_MAX)) (PreH3 : (h1 >= 0)) (PreH4 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) >= 0)) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c <> 0)) (PreH8 : (h1 <> h2)) (PreH9 : (ne = (base + no ))) (PreH10 : (hs = ((base + ho ) + pos ))) (PreH11 : (0 < base)) (PreH12 : ((base + length ) <= UINT_MAX)) (PreH13 : (gs_inputs bytes length ho hl no 3 )) (PreH14 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH15 : (0 <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH18 : (0 <= c)) (PreH19 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> (hs + (1 * sizeof(UCHAR))))
  **  ((( &( "h2" ) )) # UInt  |-> (unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)))
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= ((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ”
  &&  “ (gs_bytes bytes ) ”
).

Definition strstr3_partial_solve_wit_5_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) <= UINT_MAX)) (PreH3 : (h1 >= 0)) (PreH4 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) >= 0)) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c <> 0)) (PreH8 : (h1 <> h2)) (PreH9 : (ne = (base + no ))) (PreH10 : (hs = ((base + ho ) + pos ))) (PreH11 : (0 < base)) (PreH12 : ((base + length ) <= UINT_MAX)) (PreH13 : (gs_inputs bytes length ho hl no 3 )) (PreH14 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH15 : (0 <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH18 : (0 <= c)) (PreH19 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> (hs + (1 * sizeof(UCHAR))))
  **  ((( &( "h2" ) )) # UInt  |-> (unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)))
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= ((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ”
.

Definition strstr3_partial_solve_wit_5_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) <= UINT_MAX)) (PreH3 : (h1 >= 0)) (PreH4 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) >= 0)) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c <> 0)) (PreH8 : (h1 <> h2)) (PreH9 : (ne = (base + no ))) (PreH10 : (hs = ((base + ho ) + pos ))) (PreH11 : (0 < base)) (PreH12 : ((base + length ) <= UINT_MAX)) (PreH13 : (gs_inputs bytes length ho hl no 3 )) (PreH14 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH15 : (0 <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH18 : (0 <= c)) (PreH19 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> (hs + (1 * sizeof(UCHAR))))
  **  ((( &( "h2" ) )) # UInt  |-> (unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)))
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (((((base + ho ) + pos ) + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ”
.

Definition strstr3_partial_solve_wit_5_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (h1 <= UINT_MAX)) (PreH2 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) <= UINT_MAX)) (PreH3 : (h1 >= 0)) (PreH4 : ((unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)) >= 0)) (PreH5 : (c <= INT_MAX)) (PreH6 : (c >= INT_MIN)) (PreH7 : (c <> 0)) (PreH8 : (h1 <> h2)) (PreH9 : (ne = (base + no ))) (PreH10 : (hs = ((base + ho ) + pos ))) (PreH11 : (0 < base)) (PreH12 : ((base + length ) <= UINT_MAX)) (PreH13 : (gs_inputs bytes length ho hl no 3 )) (PreH14 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH15 : (0 <= pos)) (PreH16 : (pos <= hl)) (PreH17 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH18 : (0 <= c)) (PreH19 : (c < 256)),
  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> (hs + (1 * sizeof(UCHAR))))
  **  ((( &( "h2" ) )) # UInt  |-> (unsigned_last_nbits ((Z.shiftl (Z.lor h2 c) 8)) (32)))
  **  ((( &( "h1" ) )) # UInt  |-> h1)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (UCharArray.full base length bytes )
|--
  “ (gs_bytes bytes ) ”
.

Definition strstr3_partial_solve_wit_5_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (ne: Z) (pos: Z) (hs: Z) (h2: Z) (h1: Z) (c: Z)  (PreH1 : (c <> 0)) (PreH2 : (h1 <> h2)) (PreH3 : (ne = (base + no ))) (PreH4 : (hs = ((base + ho ) + pos ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no 3 )) (PreH8 : (gs_short bytes ho hl no 3 pos h1 h2 )) (PreH9 : (0 <= pos)) (PreH10 : (pos <= hl)) (PreH11 : (c = ((@Znth Z) ((ho + pos )) (bytes) (0)))) (PreH12 : (0 <= c)) (PreH13 : (c < 256)),
  (UCharArray.full base length bytes )
|--
  “ ((hs + (1 * sizeof(UCHAR))) = (base + ((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) )) ”
  &&  “ (0 <= ((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (((hs + (1 * sizeof(UCHAR))) + ((-base) * sizeof(UCHAR))) < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  “ (c <> 0) ”
  &&  “ (h1 <> h2) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (hs = ((base + ho ) + pos )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no 3 ) ”
  &&  “ (gs_short bytes ho hl no 3 pos h1 h2 ) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= hl) ”
  &&  “ (c = ((@Znth Z) ((ho + pos )) (bytes) (0))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 256) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr3_partial_solve_wit_5 := strstr3_partial_solve_wit_5_pure -> strstr3_partial_solve_wit_5_aux.

(*----- Function strstr -----*)

Definition strstr_safety_wit_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (haystack = (base + ho ))) (PreH5 : (needle = (base + no ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strstr_safety_wit_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (gs_strchr bytes base ho hl retval_2 retval_3 )) (PreH2 : (retval_2 = ((@Znth Z) (no) (bytes) (0)))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval <> 0)) (PreH6 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH7 : (0 <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho ))) (PreH10 : (needle = (base + no ))) (PreH11 : (0 < base)) (PreH12 : ((base + length ) <= UINT_MAX)) (PreH13 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> retval_3)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strstr_safety_wit_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z)  (PreH1 : (haystack = (base + ho ))) (PreH2 : (needle = (base + no ))) (PreH3 : (ne = needle)) (PreH4 : (hs = ((base + ho ) + start ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no nl )) (PreH8 : (0 < nl)) (PreH9 : (0 <= start)) (PreH10 : (start < hl)) (PreH11 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH12 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strstr_safety_wit_4 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z)  (PreH1 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (haystack = (base + ho ))) (PreH5 : (needle = (base + no ))) (PreH6 : (ne = needle)) (PreH7 : (hs = ((base + ho ) + start ))) (PreH8 : (0 < base)) (PreH9 : ((base + length ) <= UINT_MAX)) (PreH10 : (gs_inputs bytes length ho hl no nl )) (PreH11 : (0 < nl)) (PreH12 : (0 <= start)) (PreH13 : (start < hl)) (PreH14 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH15 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strstr_safety_wit_5 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho ) + start ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no nl )) (PreH12 : (0 < nl)) (PreH13 : (0 <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH16 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition strstr_safety_wit_6 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval <> 0)) (PreH5 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH6 : (0 <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho ))) (PreH9 : (needle = (base + no ))) (PreH10 : (ne = needle)) (PreH11 : (hs = ((base + ho ) + start ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no nl )) (PreH15 : (0 < nl)) (PreH16 : (0 <= start)) (PreH17 : (start < hl)) (PreH18 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH19 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strstr_safety_wit_7 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval <> 0)) (PreH6 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH7 : (0 <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho ))) (PreH10 : (needle = (base + no ))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho ) + start ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (gs_inputs bytes length ho hl no nl )) (PreH16 : (0 < nl)) (PreH17 : (0 <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH20 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition strstr_safety_wit_8 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 < 256)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 256)) (PreH8 : (retval <> 0)) (PreH9 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH10 : (0 <= retval)) (PreH11 : (retval < 256)) (PreH12 : (haystack = (base + ho ))) (PreH13 : (needle = (base + no ))) (PreH14 : (ne = needle)) (PreH15 : (hs = ((base + ho ) + start ))) (PreH16 : (0 < base)) (PreH17 : ((base + length ) <= UINT_MAX)) (PreH18 : (gs_inputs bytes length ho hl no nl )) (PreH19 : (0 < nl)) (PreH20 : (0 <= start)) (PreH21 : (start < hl)) (PreH22 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH23 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strstr_safety_wit_9 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH3 : (0 <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval <> 0)) (PreH10 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho ))) (PreH14 : (needle = (base + no ))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho ) + start ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (gs_inputs bytes length ho hl no nl )) (PreH20 : (0 < nl)) (PreH21 : (0 <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH24 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "hs_len" ) )) # UInt64  |->_)
  **  (UCharArray.full base length bytes )
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (512 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 512) ”
.

Definition strstr_safety_wit_10 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 < nl)) (PreH2 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval <> 0)) (PreH12 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH13 : (0 <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho ))) (PreH16 : (needle = (base + no ))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho ) + start ))) (PreH19 : (0 < base)) (PreH20 : ((base + length ) <= UINT_MAX)) (PreH21 : (gs_inputs bytes length ho hl no nl )) (PreH22 : (0 < nl)) (PreH23 : (0 <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH26 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strstr_safety_wit_11 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH2 : (retval_4 >= nl)) (PreH3 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH6 : (0 <= retval_3)) (PreH7 : (retval_3 < 256)) (PreH8 : (retval_2 <> 0)) (PreH9 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH10 : (0 <= retval_2)) (PreH11 : (retval_2 < 256)) (PreH12 : (retval <> 0)) (PreH13 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH14 : (0 <= retval)) (PreH15 : (retval < 256)) (PreH16 : (haystack = (base + ho ))) (PreH17 : (needle = (base + no ))) (PreH18 : (ne = needle)) (PreH19 : (hs = ((base + ho ) + start ))) (PreH20 : (0 < base)) (PreH21 : ((base + length ) <= UINT_MAX)) (PreH22 : (gs_inputs bytes length ho hl no nl )) (PreH23 : (0 < nl)) (PreH24 : (0 <= start)) (PreH25 : (start < hl)) (PreH26 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH27 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strstr_safety_wit_12 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (retval_5 <> 0)) (PreH2 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH3 : (retval_4 >= nl)) (PreH4 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH7 : (0 <= retval_3)) (PreH8 : (retval_3 < 256)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH11 : (0 <= retval_2)) (PreH12 : (retval_2 < 256)) (PreH13 : (retval <> 0)) (PreH14 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH15 : (0 <= retval)) (PreH16 : (retval < 256)) (PreH17 : (haystack = (base + ho ))) (PreH18 : (needle = (base + no ))) (PreH19 : (ne = needle)) (PreH20 : (hs = ((base + ho ) + start ))) (PreH21 : (0 < base)) (PreH22 : ((base + length ) <= UINT_MAX)) (PreH23 : (gs_inputs bytes length ho hl no nl )) (PreH24 : (0 < nl)) (PreH25 : (0 <= start)) (PreH26 : (start < hl)) (PreH27 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH28 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (256 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 256) ”
.

Definition strstr_entail_wit_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (gs_strchr bytes base ho hl retval_2 retval_3 )) (PreH3 : (retval_2 = ((@Znth Z) (no) (bytes) (0)))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval <> 0)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho ))) (PreH11 : (needle = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
|--
  EX (start: Z) ,
  “ (haystack = (base + ho )) ”
  &&  “ (needle = (base + no )) ”
  &&  “ (needle = needle) ”
  &&  “ (retval_3 = ((base + ho ) + start )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  “ (0 < nl) ”
  &&  “ (0 <= start) ”
  &&  “ (start < hl) ”
  &&  “ (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (hp_no_match_before bytes ho hl no nl start ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (gs_strchr bytes base ho hl retval_2 retval_3 )) (PreH3 : (retval_2 = ((@Znth Z) (no) (bytes) (0)))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval <> 0)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho ))) (PreH11 : (needle = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no nl )),
  TT && emp 
|--
  EX (start: Z) ,
  “ (retval_3 = ((base + ho ) + start )) ”
  &&  “ (0 < nl) ”
  &&  “ (0 <= start) ”
  &&  “ (start < hl) ”
  &&  “ (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (hp_no_match_before bytes ho hl no nl start ) ”
  &&  emp
).

Definition strstr_return_wit_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (hp_result bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no nl retval_6 )) (PreH2 : (nl <= 256)) (PreH3 : (retval_5 <> 0)) (PreH4 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH5 : (retval_4 >= nl)) (PreH6 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH9 : (0 <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH13 : (0 <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval <> 0)) (PreH16 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho ))) (PreH20 : (needle = (base + no ))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho ) + start ))) (PreH23 : (0 < base)) (PreH24 : ((base + length ) <= UINT_MAX)) (PreH25 : (gs_inputs bytes length ho hl no nl )) (PreH26 : (0 < nl)) (PreH27 : (0 <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH30 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ (hp_result bytes base ho hl no nl retval_6 ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (hp_result bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no nl retval_6 )) (PreH2 : (nl <= 256)) (PreH3 : (retval_5 <> 0)) (PreH4 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH5 : (retval_4 >= nl)) (PreH6 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH9 : (0 <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH13 : (0 <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval <> 0)) (PreH16 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho ))) (PreH20 : (needle = (base + no ))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho ) + start ))) (PreH23 : (0 < base)) (PreH24 : ((base + length ) <= UINT_MAX)) (PreH25 : (gs_inputs bytes length ho hl no nl )) (PreH26 : (0 < nl)) (PreH27 : (0 <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH30 : (hp_no_match_before bytes ho hl no nl start )),
  TT && emp 
|--
  “ (hp_result bytes base ho hl no nl retval_6 ) ”
  &&  emp
).

Definition strstr_return_wit_1_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (hp_result bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no nl retval_6 )) (PreH2 : (nl <= 256)) (PreH3 : (retval_5 <> 0)) (PreH4 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH5 : (retval_4 >= nl)) (PreH6 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH9 : (0 <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH13 : (0 <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval <> 0)) (PreH16 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho ))) (PreH20 : (needle = (base + no ))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho ) + start ))) (PreH23 : (0 < base)) (PreH24 : ((base + length ) <= UINT_MAX)) (PreH25 : (gs_inputs bytes length ho hl no nl )) (PreH26 : (0 < nl)) (PreH27 : (0 <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH30 : (hp_no_match_before bytes ho hl no nl start )),
  (hp_result bytes base ho hl no nl retval_6 )
.

Definition strstr_return_wit_2 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (hp_result bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no (signed_last_nbits (nl) (32)) retval_6 )) (PreH2 : (nl > 256)) (PreH3 : (retval_5 <> 0)) (PreH4 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH5 : (retval_4 >= nl)) (PreH6 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH9 : (0 <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH13 : (0 <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval <> 0)) (PreH16 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho ))) (PreH20 : (needle = (base + no ))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho ) + start ))) (PreH23 : (0 < base)) (PreH24 : ((base + length ) <= UINT_MAX)) (PreH25 : (gs_inputs bytes length ho hl no nl )) (PreH26 : (0 < nl)) (PreH27 : (0 <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH30 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ (hp_result bytes base ho hl no nl retval_6 ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (hp_result bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no (signed_last_nbits (nl) (32)) retval_6 )) (PreH2 : (nl > 256)) (PreH3 : (retval_5 <> 0)) (PreH4 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH5 : (retval_4 >= nl)) (PreH6 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH9 : (0 <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH13 : (0 <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval <> 0)) (PreH16 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho ))) (PreH20 : (needle = (base + no ))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho ) + start ))) (PreH23 : (0 < base)) (PreH24 : ((base + length ) <= UINT_MAX)) (PreH25 : (gs_inputs bytes length ho hl no nl )) (PreH26 : (0 < nl)) (PreH27 : (0 <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH30 : (hp_no_match_before bytes ho hl no nl start )),
  TT && emp 
|--
  “ (hp_result bytes base ho hl no nl retval_6 ) ”
  &&  emp
).

Definition strstr_return_wit_2_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (hp_result bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no (signed_last_nbits (nl) (32)) retval_6 )) (PreH2 : (nl > 256)) (PreH3 : (retval_5 <> 0)) (PreH4 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH5 : (retval_4 >= nl)) (PreH6 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH9 : (0 <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH13 : (0 <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval <> 0)) (PreH16 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho ))) (PreH20 : (needle = (base + no ))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho ) + start ))) (PreH23 : (0 < base)) (PreH24 : ((base + length ) <= UINT_MAX)) (PreH25 : (gs_inputs bytes length ho hl no nl )) (PreH26 : (0 < nl)) (PreH27 : (0 <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH30 : (hp_no_match_before bytes ho hl no nl start )),
  (hp_result bytes base ho hl no nl retval_6 )
.

Definition strstr_return_wit_3 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (retval_5 = 0)) (PreH2 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH3 : (retval_4 >= nl)) (PreH4 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH7 : (0 <= retval_3)) (PreH8 : (retval_3 < 256)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH11 : (0 <= retval_2)) (PreH12 : (retval_2 < 256)) (PreH13 : (retval <> 0)) (PreH14 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH15 : (0 <= retval)) (PreH16 : (retval < 256)) (PreH17 : (haystack = (base + ho ))) (PreH18 : (needle = (base + no ))) (PreH19 : (ne = needle)) (PreH20 : (hs = ((base + ho ) + start ))) (PreH21 : (0 < base)) (PreH22 : ((base + length ) <= UINT_MAX)) (PreH23 : (gs_inputs bytes length ho hl no nl )) (PreH24 : (0 < nl)) (PreH25 : (0 <= start)) (PreH26 : (start < hl)) (PreH27 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH28 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ (hp_result bytes base ho hl no nl hs ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (retval_5 = 0)) (PreH2 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH3 : (retval_4 >= nl)) (PreH4 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH7 : (0 <= retval_3)) (PreH8 : (retval_3 < 256)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH11 : (0 <= retval_2)) (PreH12 : (retval_2 < 256)) (PreH13 : (retval <> 0)) (PreH14 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH15 : (0 <= retval)) (PreH16 : (retval < 256)) (PreH17 : (haystack = (base + ho ))) (PreH18 : (needle = (base + no ))) (PreH19 : (ne = needle)) (PreH20 : (hs = ((base + ho ) + start ))) (PreH21 : (0 < base)) (PreH22 : ((base + length ) <= UINT_MAX)) (PreH23 : (gs_inputs bytes length ho hl no nl )) (PreH24 : (0 < nl)) (PreH25 : (0 <= start)) (PreH26 : (start < hl)) (PreH27 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH28 : (hp_no_match_before bytes ho hl no nl start )),
  TT && emp 
|--
  “ (hp_result bytes base ho hl no nl ((base + ho ) + start ) ) ”
  &&  emp
).

Definition strstr_return_wit_3_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (retval_5 = 0)) (PreH2 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH3 : (retval_4 >= nl)) (PreH4 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH7 : (0 <= retval_3)) (PreH8 : (retval_3 < 256)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH11 : (0 <= retval_2)) (PreH12 : (retval_2 < 256)) (PreH13 : (retval <> 0)) (PreH14 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH15 : (0 <= retval)) (PreH16 : (retval < 256)) (PreH17 : (haystack = (base + ho ))) (PreH18 : (needle = (base + no ))) (PreH19 : (ne = needle)) (PreH20 : (hs = ((base + ho ) + start ))) (PreH21 : (0 < base)) (PreH22 : ((base + length ) <= UINT_MAX)) (PreH23 : (gs_inputs bytes length ho hl no nl )) (PreH24 : (0 < nl)) (PreH25 : (0 <= start)) (PreH26 : (start < hl)) (PreH27 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH28 : (hp_no_match_before bytes ho hl no nl start )),
  (hp_result bytes base ho hl no nl ((base + ho ) + start ) )
.

Definition strstr_return_wit_4 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 < nl)) (PreH2 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval <> 0)) (PreH12 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH13 : (0 <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho ))) (PreH16 : (needle = (base + no ))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho ) + start ))) (PreH19 : (0 < base)) (PreH20 : ((base + length ) <= UINT_MAX)) (PreH21 : (gs_inputs bytes length ho hl no nl )) (PreH22 : (0 < nl)) (PreH23 : (0 <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH26 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ (hp_result bytes base ho hl no nl 0 ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 < nl)) (PreH2 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval <> 0)) (PreH12 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH13 : (0 <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho ))) (PreH16 : (needle = (base + no ))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho ) + start ))) (PreH19 : (0 < base)) (PreH20 : ((base + length ) <= UINT_MAX)) (PreH21 : (gs_inputs bytes length ho hl no nl )) (PreH22 : (0 < nl)) (PreH23 : (0 <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH26 : (hp_no_match_before bytes ho hl no nl start )),
  TT && emp 
|--
  “ (hp_result bytes base ho hl no nl 0 ) ”
  &&  emp
).

Definition strstr_return_wit_4_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 < nl)) (PreH2 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval <> 0)) (PreH12 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH13 : (0 <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho ))) (PreH16 : (needle = (base + no ))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho ) + start ))) (PreH19 : (0 < base)) (PreH20 : ((base + length ) <= UINT_MAX)) (PreH21 : (gs_inputs bytes length ho hl no nl )) (PreH22 : (0 < nl)) (PreH23 : (0 <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH26 : (hp_no_match_before bytes ho hl no nl start )),
  (hp_result bytes base ho hl no nl 0 )
.

Definition strstr_return_wit_5 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (hp_result bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no 3 retval_4 )) (PreH2 : (retval_3 = 0)) (PreH3 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH4 : (0 <= retval_3)) (PreH5 : (retval_3 < 256)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH8 : (0 <= retval_2)) (PreH9 : (retval_2 < 256)) (PreH10 : (retval <> 0)) (PreH11 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH12 : (0 <= retval)) (PreH13 : (retval < 256)) (PreH14 : (haystack = (base + ho ))) (PreH15 : (needle = (base + no ))) (PreH16 : (ne = needle)) (PreH17 : (hs = ((base + ho ) + start ))) (PreH18 : (0 < base)) (PreH19 : ((base + length ) <= UINT_MAX)) (PreH20 : (gs_inputs bytes length ho hl no nl )) (PreH21 : (0 < nl)) (PreH22 : (0 <= start)) (PreH23 : (start < hl)) (PreH24 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH25 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ (hp_result bytes base ho hl no nl retval_4 ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (hp_result bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no 3 retval_4 )) (PreH2 : (retval_3 = 0)) (PreH3 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH4 : (0 <= retval_3)) (PreH5 : (retval_3 < 256)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH8 : (0 <= retval_2)) (PreH9 : (retval_2 < 256)) (PreH10 : (retval <> 0)) (PreH11 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH12 : (0 <= retval)) (PreH13 : (retval < 256)) (PreH14 : (haystack = (base + ho ))) (PreH15 : (needle = (base + no ))) (PreH16 : (ne = needle)) (PreH17 : (hs = ((base + ho ) + start ))) (PreH18 : (0 < base)) (PreH19 : ((base + length ) <= UINT_MAX)) (PreH20 : (gs_inputs bytes length ho hl no nl )) (PreH21 : (0 < nl)) (PreH22 : (0 <= start)) (PreH23 : (start < hl)) (PreH24 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH25 : (hp_no_match_before bytes ho hl no nl start )),
  TT && emp 
|--
  “ (hp_result bytes base ho hl no nl retval_4 ) ”
  &&  emp
).

Definition strstr_return_wit_5_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (hp_result bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no 3 retval_4 )) (PreH2 : (retval_3 = 0)) (PreH3 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH4 : (0 <= retval_3)) (PreH5 : (retval_3 < 256)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH8 : (0 <= retval_2)) (PreH9 : (retval_2 < 256)) (PreH10 : (retval <> 0)) (PreH11 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH12 : (0 <= retval)) (PreH13 : (retval < 256)) (PreH14 : (haystack = (base + ho ))) (PreH15 : (needle = (base + no ))) (PreH16 : (ne = needle)) (PreH17 : (hs = ((base + ho ) + start ))) (PreH18 : (0 < base)) (PreH19 : ((base + length ) <= UINT_MAX)) (PreH20 : (gs_inputs bytes length ho hl no nl )) (PreH21 : (0 < nl)) (PreH22 : (0 <= start)) (PreH23 : (start < hl)) (PreH24 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH25 : (hp_no_match_before bytes ho hl no nl start )),
  (hp_result bytes base ho hl no nl retval_4 )
.

Definition strstr_return_wit_6 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (hp_result bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no 2 retval_3 )) (PreH2 : (retval_2 = 0)) (PreH3 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval <> 0)) (PreH7 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho ))) (PreH11 : (needle = (base + no ))) (PreH12 : (ne = needle)) (PreH13 : (hs = ((base + ho ) + start ))) (PreH14 : (0 < base)) (PreH15 : ((base + length ) <= UINT_MAX)) (PreH16 : (gs_inputs bytes length ho hl no nl )) (PreH17 : (0 < nl)) (PreH18 : (0 <= start)) (PreH19 : (start < hl)) (PreH20 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH21 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ (hp_result bytes base ho hl no nl retval_3 ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (hp_result bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no 2 retval_3 )) (PreH2 : (retval_2 = 0)) (PreH3 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval <> 0)) (PreH7 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho ))) (PreH11 : (needle = (base + no ))) (PreH12 : (ne = needle)) (PreH13 : (hs = ((base + ho ) + start ))) (PreH14 : (0 < base)) (PreH15 : ((base + length ) <= UINT_MAX)) (PreH16 : (gs_inputs bytes length ho hl no nl )) (PreH17 : (0 < nl)) (PreH18 : (0 <= start)) (PreH19 : (start < hl)) (PreH20 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH21 : (hp_no_match_before bytes ho hl no nl start )),
  TT && emp 
|--
  “ (hp_result bytes base ho hl no nl retval_3 ) ”
  &&  emp
).

Definition strstr_return_wit_6_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (hp_result bytes base (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no 2 retval_3 )) (PreH2 : (retval_2 = 0)) (PreH3 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval <> 0)) (PreH7 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho ))) (PreH11 : (needle = (base + no ))) (PreH12 : (ne = needle)) (PreH13 : (hs = ((base + ho ) + start ))) (PreH14 : (0 < base)) (PreH15 : ((base + length ) <= UINT_MAX)) (PreH16 : (gs_inputs bytes length ho hl no nl )) (PreH17 : (0 < nl)) (PreH18 : (0 <= start)) (PreH19 : (start < hl)) (PreH20 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH21 : (hp_no_match_before bytes ho hl no nl start )),
  (hp_result bytes base ho hl no nl retval_3 )
.

Definition strstr_return_wit_7 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho ) + start ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no nl )) (PreH12 : (0 < nl)) (PreH13 : (0 <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH16 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ (hp_result bytes base ho hl no nl hs ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho ) + start ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no nl )) (PreH12 : (0 < nl)) (PreH13 : (0 <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH16 : (hp_no_match_before bytes ho hl no nl start )),
  TT && emp 
|--
  “ (hp_result bytes base ho hl no nl ((base + ho ) + start ) ) ”
  &&  emp
).

Definition strstr_return_wit_7_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho ) + start ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no nl )) (PreH12 : (0 < nl)) (PreH13 : (0 <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH16 : (hp_no_match_before bytes ho hl no nl start )),
  (hp_result bytes base ho hl no nl ((base + ho ) + start ) )
.

Definition strstr_return_wit_8 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (gs_strchr bytes base ho hl retval_2 retval_3 )) (PreH3 : (retval_2 = ((@Znth Z) (no) (bytes) (0)))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval <> 0)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho ))) (PreH11 : (needle = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
|--
  “ (hp_result bytes base ho hl no nl retval_3 ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (gs_strchr bytes base ho hl retval_2 retval_3 )) (PreH3 : (retval_2 = ((@Znth Z) (no) (bytes) (0)))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval <> 0)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho ))) (PreH11 : (needle = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no nl )),
  TT && emp 
|--
  “ (hp_result bytes base ho hl no nl 0 ) ”
  &&  emp
).

Definition strstr_return_wit_8_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (gs_strchr bytes base ho hl retval_2 retval_3 )) (PreH3 : (retval_2 = ((@Znth Z) (no) (bytes) (0)))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < 256)) (PreH6 : (retval <> 0)) (PreH7 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH8 : (0 <= retval)) (PreH9 : (retval < 256)) (PreH10 : (haystack = (base + ho ))) (PreH11 : (needle = (base + no ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (gs_inputs bytes length ho hl no nl )),
  (hp_result bytes base ho hl no nl 0 )
.

Definition strstr_return_wit_9 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
|--
  “ (hp_result bytes base ho hl no nl haystack ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (gs_inputs bytes length ho hl no nl )),
  TT && emp 
|--
  “ (hp_result bytes base ho hl no nl (base + ho ) ) ”
  &&  emp
).

Definition strstr_return_wit_9_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (gs_inputs bytes length ho hl no nl )),
  (hp_result bytes base ho hl no nl (base + ho ) )
.

Definition strstr_partial_solve_wit_1_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z)  (PreH1 : (haystack = (base + ho ))) (PreH2 : (needle = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no nl )),
  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  (UCharArray.full base length bytes )
|--
  “ (gs_bytes bytes ) ”
  &&  “ (no < length) ”
  &&  “ (0 <= no) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z)  (PreH1 : (haystack = (base + ho ))) (PreH2 : (needle = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no nl )),
  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= no) ”
  &&  “ (no < length) ”
  &&  “ (gs_bytes bytes ) ”
).

Definition strstr_partial_solve_wit_1_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z)  (PreH1 : (haystack = (base + ho ))) (PreH2 : (needle = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no nl )),
  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= no) ”
.

Definition strstr_partial_solve_wit_1_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z)  (PreH1 : (haystack = (base + ho ))) (PreH2 : (needle = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no nl )),
  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  (UCharArray.full base length bytes )
|--
  “ (no < length) ”
.

Definition strstr_partial_solve_wit_1_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z)  (PreH1 : (haystack = (base + ho ))) (PreH2 : (needle = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no nl )),
  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  (UCharArray.full base length bytes )
|--
  “ (gs_bytes bytes ) ”
.

Definition strstr_partial_solve_wit_1_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z)  (PreH1 : (haystack = (base + ho ))) (PreH2 : (needle = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
|--
  “ (needle = (base + no )) ”
  &&  “ (0 <= no) ”
  &&  “ (no < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  “ (haystack = (base + ho )) ”
  &&  “ (needle = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr_partial_solve_wit_1 := strstr_partial_solve_wit_1_pure -> strstr_partial_solve_wit_1_aux.

Definition strstr_partial_solve_wit_2_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
|--
  “ (gs_bytes bytes ) ”
  &&  “ (no < length) ”
  &&  “ (0 <= no) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
|--
  “ (0 <= no) ”
  &&  “ (no < length) ”
  &&  “ (gs_bytes bytes ) ”
).

Definition strstr_partial_solve_wit_2_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
|--
  “ (0 <= no) ”
.

Definition strstr_partial_solve_wit_2_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
|--
  “ (no < length) ”
.

Definition strstr_partial_solve_wit_2_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
|--
  “ (gs_bytes bytes ) ”
.

Definition strstr_partial_solve_wit_2_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
|--
  “ (needle = (base + no )) ”
  &&  “ (0 <= no) ”
  &&  “ (no < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (haystack = (base + ho )) ”
  &&  “ (needle = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr_partial_solve_wit_2 := strstr_partial_solve_wit_2_pure -> strstr_partial_solve_wit_2_aux.

Definition strstr_partial_solve_wit_3_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval <> 0)) (PreH5 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH6 : (0 <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho ))) (PreH9 : (needle = (base + no ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
|--
  “ (hp_cstring bytes ho hl ) ”
  &&  “ ((ho + hl ) < length) ”
  &&  “ (0 <= hl) ”
  &&  “ (0 <= ho) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval <> 0)) (PreH5 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH6 : (0 <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho ))) (PreH9 : (needle = (base + no ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
|--
  “ (0 <= ho) ”
  &&  “ (0 <= hl) ”
  &&  “ ((ho + hl ) < length) ”
  &&  “ (hp_cstring bytes ho hl ) ”
).

Definition strstr_partial_solve_wit_3_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval <> 0)) (PreH5 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH6 : (0 <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho ))) (PreH9 : (needle = (base + no ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
|--
  “ (0 <= ho) ”
.

Definition strstr_partial_solve_wit_3_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval <> 0)) (PreH5 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH6 : (0 <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho ))) (PreH9 : (needle = (base + no ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
|--
  “ (0 <= hl) ”
.

Definition strstr_partial_solve_wit_3_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval <> 0)) (PreH5 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH6 : (0 <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho ))) (PreH9 : (needle = (base + no ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
|--
  “ ((ho + hl ) < length) ”
.

Definition strstr_partial_solve_wit_3_pure_split_goal_4 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval <> 0)) (PreH5 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH6 : (0 <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho ))) (PreH9 : (needle = (base + no ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
|--
  “ (hp_cstring bytes ho hl ) ”
.

Definition strstr_partial_solve_wit_3_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (haystack: Z) (needle: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Znth Z) (no) (bytes) (0)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval <> 0)) (PreH5 : (retval = ((@Znth Z) (no) (bytes) (0)))) (PreH6 : (0 <= retval)) (PreH7 : (retval < 256)) (PreH8 : (haystack = (base + ho ))) (PreH9 : (needle = (base + no ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (gs_inputs bytes length ho hl no nl )),
  (UCharArray.full base length bytes )
|--
  “ (haystack = (base + ho )) ”
  &&  “ (0 <= ho) ”
  &&  “ (0 <= hl) ”
  &&  “ ((ho + hl ) < length) ”
  &&  “ (0 < retval_2) ”
  &&  “ (retval_2 < 256) ”
  &&  “ (hp_cstring bytes ho hl ) ”
  &&  “ (retval_2 = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 256) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (haystack = (base + ho )) ”
  &&  “ (needle = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr_partial_solve_wit_3 := strstr_partial_solve_wit_3_pure -> strstr_partial_solve_wit_3_aux.

Definition strstr_partial_solve_wit_4_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z)  (PreH1 : (haystack = (base + ho ))) (PreH2 : (needle = (base + no ))) (PreH3 : (ne = needle)) (PreH4 : (hs = ((base + ho ) + start ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no nl )) (PreH8 : (0 < nl)) (PreH9 : (0 <= start)) (PreH10 : (start < hl)) (PreH11 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH12 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
|--
  “ (gs_bytes bytes ) ”
  &&  “ ((no + 1 ) < length) ”
  &&  “ (0 <= (no + 1 )) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z)  (PreH1 : (haystack = (base + ho ))) (PreH2 : (needle = (base + no ))) (PreH3 : (ne = needle)) (PreH4 : (hs = ((base + ho ) + start ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no nl )) (PreH8 : (0 < nl)) (PreH9 : (0 <= start)) (PreH10 : (start < hl)) (PreH11 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH12 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= (no + 1 )) ”
  &&  “ ((no + 1 ) < length) ”
  &&  “ (gs_bytes bytes ) ”
).

Definition strstr_partial_solve_wit_4_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z)  (PreH1 : (haystack = (base + ho ))) (PreH2 : (needle = (base + no ))) (PreH3 : (ne = needle)) (PreH4 : (hs = ((base + ho ) + start ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no nl )) (PreH8 : (0 < nl)) (PreH9 : (0 <= start)) (PreH10 : (start < hl)) (PreH11 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH12 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= (no + 1 )) ”
.

Definition strstr_partial_solve_wit_4_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z)  (PreH1 : (haystack = (base + ho ))) (PreH2 : (needle = (base + no ))) (PreH3 : (ne = needle)) (PreH4 : (hs = ((base + ho ) + start ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no nl )) (PreH8 : (0 < nl)) (PreH9 : (0 <= start)) (PreH10 : (start < hl)) (PreH11 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH12 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
|--
  “ ((no + 1 ) < length) ”
.

Definition strstr_partial_solve_wit_4_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z)  (PreH1 : (haystack = (base + ho ))) (PreH2 : (needle = (base + no ))) (PreH3 : (ne = needle)) (PreH4 : (hs = ((base + ho ) + start ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no nl )) (PreH8 : (0 < nl)) (PreH9 : (0 <= start)) (PreH10 : (start < hl)) (PreH11 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH12 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
|--
  “ (gs_bytes bytes ) ”
.

Definition strstr_partial_solve_wit_4_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z)  (PreH1 : (haystack = (base + ho ))) (PreH2 : (needle = (base + no ))) (PreH3 : (ne = needle)) (PreH4 : (hs = ((base + ho ) + start ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no nl )) (PreH8 : (0 < nl)) (PreH9 : (0 <= start)) (PreH10 : (start < hl)) (PreH11 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH12 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ ((ne + (1 * sizeof(UCHAR))) = (base + (no + 1 ) )) ”
  &&  “ (0 <= (no + 1 )) ”
  &&  “ ((no + 1 ) < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  “ (haystack = (base + ho )) ”
  &&  “ (needle = (base + no )) ”
  &&  “ (ne = needle) ”
  &&  “ (hs = ((base + ho ) + start )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  “ (0 < nl) ”
  &&  “ (0 <= start) ”
  &&  “ (start < hl) ”
  &&  “ (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (hp_no_match_before bytes ho hl no nl start ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr_partial_solve_wit_4 := strstr_partial_solve_wit_4_pure -> strstr_partial_solve_wit_4_aux.

Definition strstr_partial_solve_wit_5_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho ) + start ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no nl )) (PreH12 : (0 < nl)) (PreH13 : (0 <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH16 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (gs_bytes bytes ) ”
  &&  “ ((no + 2 ) < length) ”
  &&  “ (0 <= (no + 2 )) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho ) + start ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no nl )) (PreH12 : (0 < nl)) (PreH13 : (0 <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH16 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= (no + 2 )) ”
  &&  “ ((no + 2 ) < length) ”
  &&  “ (gs_bytes bytes ) ”
).

Definition strstr_partial_solve_wit_5_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho ) + start ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no nl )) (PreH12 : (0 < nl)) (PreH13 : (0 <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH16 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= (no + 2 )) ”
.

Definition strstr_partial_solve_wit_5_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho ) + start ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no nl )) (PreH12 : (0 < nl)) (PreH13 : (0 <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH16 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ ((no + 2 ) < length) ”
.

Definition strstr_partial_solve_wit_5_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho ) + start ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no nl )) (PreH12 : (0 < nl)) (PreH13 : (0 <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH16 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (gs_bytes bytes ) ”
.

Definition strstr_partial_solve_wit_5_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH3 : (0 <= retval)) (PreH4 : (retval < 256)) (PreH5 : (haystack = (base + ho ))) (PreH6 : (needle = (base + no ))) (PreH7 : (ne = needle)) (PreH8 : (hs = ((base + ho ) + start ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (gs_inputs bytes length ho hl no nl )) (PreH12 : (0 < nl)) (PreH13 : (0 <= start)) (PreH14 : (start < hl)) (PreH15 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH16 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ ((ne + (2 * sizeof(UCHAR))) = (base + (no + 2 ) )) ”
  &&  “ (0 <= (no + 2 )) ”
  &&  “ ((no + 2 ) < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = ((@Znth Z) ((no + 1 )) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (haystack = (base + ho )) ”
  &&  “ (needle = (base + no )) ”
  &&  “ (ne = needle) ”
  &&  “ (hs = ((base + ho ) + start )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  “ (0 < nl) ”
  &&  “ (0 <= start) ”
  &&  “ (start < hl) ”
  &&  “ (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (hp_no_match_before bytes ho hl no nl start ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr_partial_solve_wit_5 := strstr_partial_solve_wit_5_pure -> strstr_partial_solve_wit_5_aux.

Definition strstr_partial_solve_wit_6_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval <> 0)) (PreH6 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH7 : (0 <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho ))) (PreH10 : (needle = (base + no ))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho ) + start ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (gs_inputs bytes length ho hl no nl )) (PreH16 : (0 < nl)) (PreH17 : (0 <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH20 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (gs_inputs bytes length (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) no 2 ) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval <> 0)) (PreH6 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH7 : (0 <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho ))) (PreH10 : (needle = (base + no ))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho ) + start ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (gs_inputs bytes length ho hl no nl )) (PreH16 : (0 < nl)) (PreH17 : (0 <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH20 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (gs_inputs bytes length (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) no 2 ) ”
).

Definition strstr_partial_solve_wit_6_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval <> 0)) (PreH6 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH7 : (0 <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho ))) (PreH10 : (needle = (base + no ))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho ) + start ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (gs_inputs bytes length ho hl no nl )) (PreH16 : (0 < nl)) (PreH17 : (0 <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH20 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (gs_inputs bytes length (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) no 2 ) ”
.

Definition strstr_partial_solve_wit_6_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval <> 0)) (PreH6 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH7 : (0 <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho ))) (PreH10 : (needle = (base + no ))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho ) + start ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (gs_inputs bytes length ho hl no nl )) (PreH16 : (0 < nl)) (PreH17 : (0 <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH20 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ (hs = (base + (hs + ((-base) * sizeof(UCHAR))) )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no 2 ) ”
  &&  “ (retval_2 = 0) ”
  &&  “ (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 256) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = ((@Znth Z) ((no + 1 )) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (haystack = (base + ho )) ”
  &&  “ (needle = (base + no )) ”
  &&  “ (ne = needle) ”
  &&  “ (hs = ((base + ho ) + start )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  “ (0 < nl) ”
  &&  “ (0 <= start) ”
  &&  “ (start < hl) ”
  &&  “ (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (hp_no_match_before bytes ho hl no nl start ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr_partial_solve_wit_6 := strstr_partial_solve_wit_6_pure -> strstr_partial_solve_wit_6_aux.

Definition strstr_partial_solve_wit_7_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval <> 0)) (PreH6 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH7 : (0 <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho ))) (PreH10 : (needle = (base + no ))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho ) + start ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (gs_inputs bytes length ho hl no nl )) (PreH16 : (0 < nl)) (PreH17 : (0 <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH20 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (gs_bytes bytes ) ”
  &&  “ ((no + 3 ) < length) ”
  &&  “ (0 <= (no + 3 )) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval <> 0)) (PreH6 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH7 : (0 <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho ))) (PreH10 : (needle = (base + no ))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho ) + start ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (gs_inputs bytes length ho hl no nl )) (PreH16 : (0 < nl)) (PreH17 : (0 <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH20 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= (no + 3 )) ”
  &&  “ ((no + 3 ) < length) ”
  &&  “ (gs_bytes bytes ) ”
).

Definition strstr_partial_solve_wit_7_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval <> 0)) (PreH6 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH7 : (0 <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho ))) (PreH10 : (needle = (base + no ))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho ) + start ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (gs_inputs bytes length ho hl no nl )) (PreH16 : (0 < nl)) (PreH17 : (0 <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH20 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= (no + 3 )) ”
.

Definition strstr_partial_solve_wit_7_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval <> 0)) (PreH6 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH7 : (0 <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho ))) (PreH10 : (needle = (base + no ))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho ) + start ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (gs_inputs bytes length ho hl no nl )) (PreH16 : (0 < nl)) (PreH17 : (0 <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH20 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ ((no + 3 ) < length) ”
.

Definition strstr_partial_solve_wit_7_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval <> 0)) (PreH6 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH7 : (0 <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho ))) (PreH10 : (needle = (base + no ))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho ) + start ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (gs_inputs bytes length ho hl no nl )) (PreH16 : (0 < nl)) (PreH17 : (0 <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH20 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (gs_bytes bytes ) ”
.

Definition strstr_partial_solve_wit_7_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < 256)) (PreH5 : (retval <> 0)) (PreH6 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH7 : (0 <= retval)) (PreH8 : (retval < 256)) (PreH9 : (haystack = (base + ho ))) (PreH10 : (needle = (base + no ))) (PreH11 : (ne = needle)) (PreH12 : (hs = ((base + ho ) + start ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (gs_inputs bytes length ho hl no nl )) (PreH16 : (0 < nl)) (PreH17 : (0 <= start)) (PreH18 : (start < hl)) (PreH19 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH20 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ ((ne + (3 * sizeof(UCHAR))) = (base + (no + 3 ) )) ”
  &&  “ (0 <= (no + 3 )) ”
  &&  “ ((no + 3 ) < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 256) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = ((@Znth Z) ((no + 1 )) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (haystack = (base + ho )) ”
  &&  “ (needle = (base + no )) ”
  &&  “ (ne = needle) ”
  &&  “ (hs = ((base + ho ) + start )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  “ (0 < nl) ”
  &&  “ (0 <= start) ”
  &&  “ (start < hl) ”
  &&  “ (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (hp_no_match_before bytes ho hl no nl start ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr_partial_solve_wit_7 := strstr_partial_solve_wit_7_pure -> strstr_partial_solve_wit_7_aux.

Definition strstr_partial_solve_wit_8_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH3 : (0 <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval <> 0)) (PreH10 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho ))) (PreH14 : (needle = (base + no ))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho ) + start ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (gs_inputs bytes length ho hl no nl )) (PreH20 : (0 < nl)) (PreH21 : (0 <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH24 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (gs_inputs bytes length (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) no 3 ) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH3 : (0 <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval <> 0)) (PreH10 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho ))) (PreH14 : (needle = (base + no ))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho ) + start ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (gs_inputs bytes length ho hl no nl )) (PreH20 : (0 < nl)) (PreH21 : (0 <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH24 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (gs_inputs bytes length (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) no 3 ) ”
).

Definition strstr_partial_solve_wit_8_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH3 : (0 <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval <> 0)) (PreH10 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho ))) (PreH14 : (needle = (base + no ))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho ) + start ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (gs_inputs bytes length ho hl no nl )) (PreH20 : (0 < nl)) (PreH21 : (0 <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH24 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (gs_inputs bytes length (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) no 3 ) ”
.

Definition strstr_partial_solve_wit_8_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH3 : (0 <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval <> 0)) (PreH10 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho ))) (PreH14 : (needle = (base + no ))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho ) + start ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (gs_inputs bytes length ho hl no nl )) (PreH20 : (0 < nl)) (PreH21 : (0 <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH24 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ (hs = (base + (hs + ((-base) * sizeof(UCHAR))) )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no 3 ) ”
  &&  “ (retval_3 = 0) ”
  &&  “ (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0))) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 < 256) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 256) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = ((@Znth Z) ((no + 1 )) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (haystack = (base + ho )) ”
  &&  “ (needle = (base + no )) ”
  &&  “ (ne = needle) ”
  &&  “ (hs = ((base + ho ) + start )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  “ (0 < nl) ”
  &&  “ (0 <= start) ”
  &&  “ (start < hl) ”
  &&  “ (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (hp_no_match_before bytes ho hl no nl start ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr_partial_solve_wit_8 := strstr_partial_solve_wit_8_pure -> strstr_partial_solve_wit_8_aux.

Definition strstr_partial_solve_wit_9_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH3 : (0 <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval <> 0)) (PreH10 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho ))) (PreH14 : (needle = (base + no ))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho ) + start ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (gs_inputs bytes length ho hl no nl )) (PreH20 : (0 < nl)) (PreH21 : (0 <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH24 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "ne_len" ) )) # UInt64  |->_)
  **  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (hp_cstring bytes no nl ) ”
  &&  “ ((no + nl ) < length) ”
  &&  “ (0 <= no) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH3 : (0 <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval <> 0)) (PreH10 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho ))) (PreH14 : (needle = (base + no ))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho ) + start ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (gs_inputs bytes length ho hl no nl )) (PreH20 : (0 < nl)) (PreH21 : (0 <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH24 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "ne_len" ) )) # UInt64  |->_)
  **  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= no) ”
  &&  “ ((no + nl ) < length) ”
  &&  “ (hp_cstring bytes no nl ) ”
).

Definition strstr_partial_solve_wit_9_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH3 : (0 <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval <> 0)) (PreH10 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho ))) (PreH14 : (needle = (base + no ))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho ) + start ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (gs_inputs bytes length ho hl no nl )) (PreH20 : (0 < nl)) (PreH21 : (0 <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH24 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "ne_len" ) )) # UInt64  |->_)
  **  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= no) ”
.

Definition strstr_partial_solve_wit_9_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH3 : (0 <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval <> 0)) (PreH10 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho ))) (PreH14 : (needle = (base + no ))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho ) + start ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (gs_inputs bytes length ho hl no nl )) (PreH20 : (0 < nl)) (PreH21 : (0 <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH24 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "ne_len" ) )) # UInt64  |->_)
  **  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ ((no + nl ) < length) ”
.

Definition strstr_partial_solve_wit_9_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH3 : (0 <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval <> 0)) (PreH10 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho ))) (PreH14 : (needle = (base + no ))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho ) + start ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (gs_inputs bytes length ho hl no nl )) (PreH20 : (0 < nl)) (PreH21 : (0 <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH24 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "ne_len" ) )) # UInt64  |->_)
  **  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (hp_cstring bytes no nl ) ”
.

Definition strstr_partial_solve_wit_9_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH3 : (0 <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval <> 0)) (PreH10 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho ))) (PreH14 : (needle = (base + no ))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho ) + start ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (gs_inputs bytes length ho hl no nl )) (PreH20 : (0 < nl)) (PreH21 : (0 <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH24 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ (ne = (base + no )) ”
  &&  “ (0 <= no) ”
  &&  “ (0 <= nl) ”
  &&  “ ((no + nl ) < length) ”
  &&  “ (hp_cstring bytes no nl ) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0))) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 < 256) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 256) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = ((@Znth Z) ((no + 1 )) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (haystack = (base + ho )) ”
  &&  “ (needle = (base + no )) ”
  &&  “ (ne = needle) ”
  &&  “ (hs = ((base + ho ) + start )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  “ (0 < nl) ”
  &&  “ (0 <= start) ”
  &&  “ (start < hl) ”
  &&  “ (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (hp_no_match_before bytes ho hl no nl start ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr_partial_solve_wit_9 := strstr_partial_solve_wit_9_pure -> strstr_partial_solve_wit_9_aux.

Definition strstr_partial_solve_wit_10_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH3 : (0 <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval <> 0)) (PreH10 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho ))) (PreH14 : (needle = (base + no ))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho ) + start ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (gs_inputs bytes length ho hl no nl )) (PreH20 : (0 < nl)) (PreH21 : (0 <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH24 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "hs_len" ) )) # UInt64  |->_)
  **  (UCharArray.full base length bytes )
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (hp_cstring bytes (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) ) ”
  &&  “ (((((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) + ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) ) < length) ”
  &&  “ (0 <= (((base + ho ) + start ) + ((-base) * sizeof(UCHAR)))) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (nl >= 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval <> 0)) (PreH12 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH13 : (0 <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho ))) (PreH16 : (needle = (base + no ))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho ) + start ))) (PreH19 : (0 < base)) (PreH20 : ((base + length ) <= UINT_MAX)) (PreH21 : (gs_inputs bytes length ho hl no nl )) (PreH22 : (0 < nl)) (PreH23 : (0 <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH26 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "hs_len" ) )) # UInt64  |->_)
  **  (UCharArray.full base length bytes )
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= (((base + ho ) + start ) + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (((((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) + ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) ) < length) ”
  &&  “ (hp_cstring bytes (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) ) ”
).

Definition strstr_partial_solve_wit_10_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (nl >= 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval <> 0)) (PreH12 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH13 : (0 <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho ))) (PreH16 : (needle = (base + no ))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho ) + start ))) (PreH19 : (0 < base)) (PreH20 : ((base + length ) <= UINT_MAX)) (PreH21 : (gs_inputs bytes length ho hl no nl )) (PreH22 : (0 < nl)) (PreH23 : (0 <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH26 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "hs_len" ) )) # UInt64  |->_)
  **  (UCharArray.full base length bytes )
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= (((base + ho ) + start ) + ((-base) * sizeof(UCHAR)))) ”
.

Definition strstr_partial_solve_wit_10_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (nl >= 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval <> 0)) (PreH12 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH13 : (0 <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho ))) (PreH16 : (needle = (base + no ))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho ) + start ))) (PreH19 : (0 < base)) (PreH20 : ((base + length ) <= UINT_MAX)) (PreH21 : (gs_inputs bytes length ho hl no nl )) (PreH22 : (0 < nl)) (PreH23 : (0 <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH26 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "hs_len" ) )) # UInt64  |->_)
  **  (UCharArray.full base length bytes )
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (((((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) + ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) ) < length) ”
.

Definition strstr_partial_solve_wit_10_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (nl >= 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval <> 0)) (PreH12 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH13 : (0 <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho ))) (PreH16 : (needle = (base + no ))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho ) + start ))) (PreH19 : (0 < base)) (PreH20 : ((base + length ) <= UINT_MAX)) (PreH21 : (gs_inputs bytes length ho hl no nl )) (PreH22 : (0 < nl)) (PreH23 : (0 <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH26 : (hp_no_match_before bytes ho hl no nl start )),
  ((( &( "hs_len" ) )) # UInt64  |->_)
  **  (UCharArray.full base length bytes )
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (hp_cstring bytes (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) ) ”
.

Definition strstr_partial_solve_wit_10_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH3 : (0 <= retval_3)) (PreH4 : (retval_3 < 256)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < 256)) (PreH9 : (retval <> 0)) (PreH10 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH11 : (0 <= retval)) (PreH12 : (retval < 256)) (PreH13 : (haystack = (base + ho ))) (PreH14 : (needle = (base + no ))) (PreH15 : (ne = needle)) (PreH16 : (hs = ((base + ho ) + start ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (gs_inputs bytes length ho hl no nl )) (PreH20 : (0 < nl)) (PreH21 : (0 <= start)) (PreH22 : (start < hl)) (PreH23 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH24 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ (hs = (base + (hs + ((-base) * sizeof(UCHAR))) )) ”
  &&  “ (0 <= (hs + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (0 <= ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) )) ”
  &&  “ (((hs + ((-base) * sizeof(UCHAR))) + ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) ) < length) ”
  &&  “ (hp_cstring bytes (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) ) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0))) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 < 256) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 256) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = ((@Znth Z) ((no + 1 )) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (haystack = (base + ho )) ”
  &&  “ (needle = (base + no )) ”
  &&  “ (ne = needle) ”
  &&  “ (hs = ((base + ho ) + start )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  “ (0 < nl) ”
  &&  “ (0 <= start) ”
  &&  “ (start < hl) ”
  &&  “ (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (hp_no_match_before bytes ho hl no nl start ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr_partial_solve_wit_10 := strstr_partial_solve_wit_10_pure -> strstr_partial_solve_wit_10_aux.

Definition strstr_partial_solve_wit_11_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 >= nl)) (PreH2 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval <> 0)) (PreH12 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH13 : (0 <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho ))) (PreH16 : (needle = (base + no ))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho ) + start ))) (PreH19 : (0 < base)) (PreH20 : ((base + length ) <= UINT_MAX)) (PreH21 : (gs_inputs bytes length ho hl no nl )) (PreH22 : (0 < nl)) (PreH23 : (0 <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH26 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ ((no + nl ) <= length) ”
  &&  “ (((((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) + nl ) <= length) ”
  &&  “ (0 <= no) ”
  &&  “ (0 <= (((base + ho ) + start ) + ((-base) * sizeof(UCHAR)))) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (retval_4 >= nl)) (PreH6 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH9 : (0 <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH13 : (0 <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval <> 0)) (PreH16 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho ))) (PreH20 : (needle = (base + no ))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho ) + start ))) (PreH23 : (0 < base)) (PreH24 : ((base + length ) <= UINT_MAX)) (PreH25 : (gs_inputs bytes length ho hl no nl )) (PreH26 : (0 < nl)) (PreH27 : (0 <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH30 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= (((base + ho ) + start ) + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (0 <= no) ”
  &&  “ (((((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) + nl ) <= length) ”
  &&  “ ((no + nl ) <= length) ”
).

Definition strstr_partial_solve_wit_11_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (retval_4 >= nl)) (PreH6 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH9 : (0 <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH13 : (0 <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval <> 0)) (PreH16 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho ))) (PreH20 : (needle = (base + no ))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho ) + start ))) (PreH23 : (0 < base)) (PreH24 : ((base + length ) <= UINT_MAX)) (PreH25 : (gs_inputs bytes length ho hl no nl )) (PreH26 : (0 < nl)) (PreH27 : (0 <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH30 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= (((base + ho ) + start ) + ((-base) * sizeof(UCHAR)))) ”
.

Definition strstr_partial_solve_wit_11_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (retval_4 >= nl)) (PreH6 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH9 : (0 <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH13 : (0 <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval <> 0)) (PreH16 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho ))) (PreH20 : (needle = (base + no ))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho ) + start ))) (PreH23 : (0 < base)) (PreH24 : ((base + length ) <= UINT_MAX)) (PreH25 : (gs_inputs bytes length ho hl no nl )) (PreH26 : (0 < nl)) (PreH27 : (0 <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH30 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= no) ”
.

Definition strstr_partial_solve_wit_11_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (retval_4 >= nl)) (PreH6 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH9 : (0 <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH13 : (0 <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval <> 0)) (PreH16 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho ))) (PreH20 : (needle = (base + no ))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho ) + start ))) (PreH23 : (0 < base)) (PreH24 : ((base + length ) <= UINT_MAX)) (PreH25 : (gs_inputs bytes length ho hl no nl )) (PreH26 : (0 < nl)) (PreH27 : (0 <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH30 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (((((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) + nl ) <= length) ”
.

Definition strstr_partial_solve_wit_11_pure_split_goal_4 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (retval_4 >= nl)) (PreH6 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH9 : (0 <= retval_3)) (PreH10 : (retval_3 < 256)) (PreH11 : (retval_2 <> 0)) (PreH12 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH13 : (0 <= retval_2)) (PreH14 : (retval_2 < 256)) (PreH15 : (retval <> 0)) (PreH16 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH17 : (0 <= retval)) (PreH18 : (retval < 256)) (PreH19 : (haystack = (base + ho ))) (PreH20 : (needle = (base + no ))) (PreH21 : (ne = needle)) (PreH22 : (hs = ((base + ho ) + start ))) (PreH23 : (0 < base)) (PreH24 : ((base + length ) <= UINT_MAX)) (PreH25 : (gs_inputs bytes length ho hl no nl )) (PreH26 : (0 < nl)) (PreH27 : (0 <= start)) (PreH28 : (start < hl)) (PreH29 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH30 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ ((no + nl ) <= length) ”
.

Definition strstr_partial_solve_wit_11_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 >= nl)) (PreH2 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 < 256)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < 256)) (PreH11 : (retval <> 0)) (PreH12 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH13 : (0 <= retval)) (PreH14 : (retval < 256)) (PreH15 : (haystack = (base + ho ))) (PreH16 : (needle = (base + no ))) (PreH17 : (ne = needle)) (PreH18 : (hs = ((base + ho ) + start ))) (PreH19 : (0 < base)) (PreH20 : ((base + length ) <= UINT_MAX)) (PreH21 : (gs_inputs bytes length ho hl no nl )) (PreH22 : (0 < nl)) (PreH23 : (0 <= start)) (PreH24 : (start < hl)) (PreH25 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH26 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ (hs = (base + (hs + ((-base) * sizeof(UCHAR))) )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 <= (hs + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (0 <= no) ”
  &&  “ (0 <= nl) ”
  &&  “ (((hs + ((-base) * sizeof(UCHAR))) + nl ) <= length) ”
  &&  “ ((no + nl ) <= length) ”
  &&  “ (retval_4 >= nl) ”
  &&  “ (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 ) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0))) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 < 256) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 256) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = ((@Znth Z) ((no + 1 )) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (haystack = (base + ho )) ”
  &&  “ (needle = (base + no )) ”
  &&  “ (ne = needle) ”
  &&  “ (hs = ((base + ho ) + start )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  “ (0 < nl) ”
  &&  “ (0 <= start) ”
  &&  “ (start < hl) ”
  &&  “ (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (hp_no_match_before bytes ho hl no nl start ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr_partial_solve_wit_11 := strstr_partial_solve_wit_11_pure -> strstr_partial_solve_wit_11_aux.

Definition strstr_partial_solve_wit_12_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl > 256)) (PreH2 : (retval_5 <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH4 : (retval_4 >= nl)) (PreH5 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH6 : (retval_3 <> 0)) (PreH7 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH8 : (0 <= retval_3)) (PreH9 : (retval_3 < 256)) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH12 : (0 <= retval_2)) (PreH13 : (retval_2 < 256)) (PreH14 : (retval <> 0)) (PreH15 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH16 : (0 <= retval)) (PreH17 : (retval < 256)) (PreH18 : (haystack = (base + ho ))) (PreH19 : (needle = (base + no ))) (PreH20 : (ne = needle)) (PreH21 : (hs = ((base + ho ) + start ))) (PreH22 : (0 < base)) (PreH23 : ((base + length ) <= UINT_MAX)) (PreH24 : (gs_inputs bytes length ho hl no nl )) (PreH25 : (0 < nl)) (PreH26 : (0 <= start)) (PreH27 : (start < hl)) (PreH28 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH29 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (retval_4 <= ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) )) ”
  &&  “ ((signed_last_nbits (nl) (32)) <= retval_4) ”
  &&  “ (256 < (signed_last_nbits (nl) (32))) ”
  &&  “ (gs_inputs bytes length (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) no (signed_last_nbits (nl) (32)) ) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (nl > 256)) (PreH6 : (retval_5 <> 0)) (PreH7 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH8 : (retval_4 >= nl)) (PreH9 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH12 : (0 <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH16 : (0 <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval <> 0)) (PreH19 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH20 : (0 <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho ))) (PreH23 : (needle = (base + no ))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho ) + start ))) (PreH26 : (0 < base)) (PreH27 : ((base + length ) <= UINT_MAX)) (PreH28 : (gs_inputs bytes length ho hl no nl )) (PreH29 : (0 < nl)) (PreH30 : (0 <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH33 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (gs_inputs bytes length (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) no (signed_last_nbits (nl) (32)) ) ”
  &&  “ (256 < (signed_last_nbits (nl) (32))) ”
  &&  “ ((signed_last_nbits (nl) (32)) <= retval_4) ”
  &&  “ (retval_4 <= ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) )) ”
).

Definition strstr_partial_solve_wit_12_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (nl > 256)) (PreH6 : (retval_5 <> 0)) (PreH7 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH8 : (retval_4 >= nl)) (PreH9 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH12 : (0 <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH16 : (0 <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval <> 0)) (PreH19 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH20 : (0 <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho ))) (PreH23 : (needle = (base + no ))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho ) + start ))) (PreH26 : (0 < base)) (PreH27 : ((base + length ) <= UINT_MAX)) (PreH28 : (gs_inputs bytes length ho hl no nl )) (PreH29 : (0 < nl)) (PreH30 : (0 <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH33 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (gs_inputs bytes length (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) no (signed_last_nbits (nl) (32)) ) ”
.

Definition strstr_partial_solve_wit_12_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (nl > 256)) (PreH6 : (retval_5 <> 0)) (PreH7 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH8 : (retval_4 >= nl)) (PreH9 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH12 : (0 <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH16 : (0 <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval <> 0)) (PreH19 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH20 : (0 <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho ))) (PreH23 : (needle = (base + no ))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho ) + start ))) (PreH26 : (0 < base)) (PreH27 : ((base + length ) <= UINT_MAX)) (PreH28 : (gs_inputs bytes length ho hl no nl )) (PreH29 : (0 < nl)) (PreH30 : (0 <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH33 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (256 < (signed_last_nbits (nl) (32))) ”
.

Definition strstr_partial_solve_wit_12_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (nl > 256)) (PreH6 : (retval_5 <> 0)) (PreH7 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH8 : (retval_4 >= nl)) (PreH9 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH12 : (0 <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH16 : (0 <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval <> 0)) (PreH19 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH20 : (0 <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho ))) (PreH23 : (needle = (base + no ))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho ) + start ))) (PreH26 : (0 < base)) (PreH27 : ((base + length ) <= UINT_MAX)) (PreH28 : (gs_inputs bytes length ho hl no nl )) (PreH29 : (0 < nl)) (PreH30 : (0 <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH33 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ ((signed_last_nbits (nl) (32)) <= retval_4) ”
.

Definition strstr_partial_solve_wit_12_pure_split_goal_4 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (nl > 256)) (PreH6 : (retval_5 <> 0)) (PreH7 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH8 : (retval_4 >= nl)) (PreH9 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH12 : (0 <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH16 : (0 <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval <> 0)) (PreH19 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH20 : (0 <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho ))) (PreH23 : (needle = (base + no ))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho ) + start ))) (PreH26 : (0 < base)) (PreH27 : ((base + length ) <= UINT_MAX)) (PreH28 : (gs_inputs bytes length ho hl no nl )) (PreH29 : (0 < nl)) (PreH30 : (0 <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH33 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (retval_4 <= ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) )) ”
.

Definition strstr_partial_solve_wit_12_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl > 256)) (PreH2 : (retval_5 <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH4 : (retval_4 >= nl)) (PreH5 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH6 : (retval_3 <> 0)) (PreH7 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH8 : (0 <= retval_3)) (PreH9 : (retval_3 < 256)) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH12 : (0 <= retval_2)) (PreH13 : (retval_2 < 256)) (PreH14 : (retval <> 0)) (PreH15 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH16 : (0 <= retval)) (PreH17 : (retval < 256)) (PreH18 : (haystack = (base + ho ))) (PreH19 : (needle = (base + no ))) (PreH20 : (ne = needle)) (PreH21 : (hs = ((base + ho ) + start ))) (PreH22 : (0 < base)) (PreH23 : ((base + length ) <= UINT_MAX)) (PreH24 : (gs_inputs bytes length ho hl no nl )) (PreH25 : (0 < nl)) (PreH26 : (0 <= start)) (PreH27 : (start < hl)) (PreH28 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH29 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ (hs = (base + (hs + ((-base) * sizeof(UCHAR))) )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no (signed_last_nbits (nl) (32)) ) ”
  &&  “ (256 < (signed_last_nbits (nl) (32))) ”
  &&  “ ((signed_last_nbits (nl) (32)) <= retval_4) ”
  &&  “ (retval_4 <= ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) )) ”
  &&  “ (nl > 256) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 ) ”
  &&  “ (retval_4 >= nl) ”
  &&  “ (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 ) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0))) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 < 256) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 256) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = ((@Znth Z) ((no + 1 )) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (haystack = (base + ho )) ”
  &&  “ (needle = (base + no )) ”
  &&  “ (ne = needle) ”
  &&  “ (hs = ((base + ho ) + start )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  “ (0 < nl) ”
  &&  “ (0 <= start) ”
  &&  “ (start < hl) ”
  &&  “ (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (hp_no_match_before bytes ho hl no nl start ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr_partial_solve_wit_12 := strstr_partial_solve_wit_12_pure -> strstr_partial_solve_wit_12_aux.

Definition strstr_partial_solve_wit_13_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= 256)) (PreH2 : (retval_5 <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH4 : (retval_4 >= nl)) (PreH5 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH6 : (retval_3 <> 0)) (PreH7 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH8 : (0 <= retval_3)) (PreH9 : (retval_3 < 256)) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH12 : (0 <= retval_2)) (PreH13 : (retval_2 < 256)) (PreH14 : (retval <> 0)) (PreH15 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH16 : (0 <= retval)) (PreH17 : (retval < 256)) (PreH18 : (haystack = (base + ho ))) (PreH19 : (needle = (base + no ))) (PreH20 : (ne = needle)) (PreH21 : (hs = ((base + ho ) + start ))) (PreH22 : (0 < base)) (PreH23 : ((base + length ) <= UINT_MAX)) (PreH24 : (gs_inputs bytes length ho hl no nl )) (PreH25 : (0 < nl)) (PreH26 : (0 <= start)) (PreH27 : (start < hl)) (PreH28 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH29 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (hp_inputs bytes length (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) no nl ) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ ((no + nl ) <= length) ”
  &&  “ (((((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) + ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) ) < length) ”
  &&  “ (3 <= nl) ”
  &&  “ (hp_cstring bytes (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) ) ”
  &&  “ (retval_4 <= ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) )) ”
  &&  “ (0 <= no) ”
  &&  “ (0 <= (((base + ho ) + start ) + ((-base) * sizeof(UCHAR)))) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 <> 0)) (PreH7 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH8 : (retval_4 >= nl)) (PreH9 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH12 : (0 <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH16 : (0 <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval <> 0)) (PreH19 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH20 : (0 <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho ))) (PreH23 : (needle = (base + no ))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho ) + start ))) (PreH26 : (0 < base)) (PreH27 : ((base + length ) <= UINT_MAX)) (PreH28 : (gs_inputs bytes length ho hl no nl )) (PreH29 : (0 < nl)) (PreH30 : (0 <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH33 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= (((base + ho ) + start ) + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (0 <= no) ”
  &&  “ (retval_4 <= ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) )) ”
  &&  “ (hp_cstring bytes (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) ) ”
  &&  “ (3 <= nl) ”
  &&  “ (((((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) + ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) ) < length) ”
  &&  “ ((no + nl ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) no nl ) ”
).

Definition strstr_partial_solve_wit_13_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 <> 0)) (PreH7 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH8 : (retval_4 >= nl)) (PreH9 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH12 : (0 <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH16 : (0 <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval <> 0)) (PreH19 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH20 : (0 <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho ))) (PreH23 : (needle = (base + no ))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho ) + start ))) (PreH26 : (0 < base)) (PreH27 : ((base + length ) <= UINT_MAX)) (PreH28 : (gs_inputs bytes length ho hl no nl )) (PreH29 : (0 < nl)) (PreH30 : (0 <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH33 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= (((base + ho ) + start ) + ((-base) * sizeof(UCHAR)))) ”
.

Definition strstr_partial_solve_wit_13_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 <> 0)) (PreH7 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH8 : (retval_4 >= nl)) (PreH9 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH12 : (0 <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH16 : (0 <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval <> 0)) (PreH19 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH20 : (0 <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho ))) (PreH23 : (needle = (base + no ))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho ) + start ))) (PreH26 : (0 < base)) (PreH27 : ((base + length ) <= UINT_MAX)) (PreH28 : (gs_inputs bytes length ho hl no nl )) (PreH29 : (0 < nl)) (PreH30 : (0 <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH33 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (0 <= no) ”
.

Definition strstr_partial_solve_wit_13_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 <> 0)) (PreH7 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH8 : (retval_4 >= nl)) (PreH9 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH12 : (0 <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH16 : (0 <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval <> 0)) (PreH19 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH20 : (0 <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho ))) (PreH23 : (needle = (base + no ))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho ) + start ))) (PreH26 : (0 < base)) (PreH27 : ((base + length ) <= UINT_MAX)) (PreH28 : (gs_inputs bytes length ho hl no nl )) (PreH29 : (0 < nl)) (PreH30 : (0 <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH33 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (retval_4 <= ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) )) ”
.

Definition strstr_partial_solve_wit_13_pure_split_goal_4 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 <> 0)) (PreH7 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH8 : (retval_4 >= nl)) (PreH9 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH12 : (0 <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH16 : (0 <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval <> 0)) (PreH19 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH20 : (0 <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho ))) (PreH23 : (needle = (base + no ))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho ) + start ))) (PreH26 : (0 < base)) (PreH27 : ((base + length ) <= UINT_MAX)) (PreH28 : (gs_inputs bytes length ho hl no nl )) (PreH29 : (0 < nl)) (PreH30 : (0 <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH33 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (hp_cstring bytes (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) ) ”
.

Definition strstr_partial_solve_wit_13_pure_split_goal_5 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 <> 0)) (PreH7 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH8 : (retval_4 >= nl)) (PreH9 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH12 : (0 <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH16 : (0 <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval <> 0)) (PreH19 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH20 : (0 <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho ))) (PreH23 : (needle = (base + no ))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho ) + start ))) (PreH26 : (0 < base)) (PreH27 : ((base + length ) <= UINT_MAX)) (PreH28 : (gs_inputs bytes length ho hl no nl )) (PreH29 : (0 < nl)) (PreH30 : (0 <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH33 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (3 <= nl) ”
.

Definition strstr_partial_solve_wit_13_pure_split_goal_6 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 <> 0)) (PreH7 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH8 : (retval_4 >= nl)) (PreH9 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH12 : (0 <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH16 : (0 <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval <> 0)) (PreH19 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH20 : (0 <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho ))) (PreH23 : (needle = (base + no ))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho ) + start ))) (PreH26 : (0 < base)) (PreH27 : ((base + length ) <= UINT_MAX)) (PreH28 : (gs_inputs bytes length ho hl no nl )) (PreH29 : (0 < nl)) (PreH30 : (0 <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH33 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (((((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) + ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) ) < length) ”
.

Definition strstr_partial_solve_wit_13_pure_split_goal_7 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 <> 0)) (PreH7 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH8 : (retval_4 >= nl)) (PreH9 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH12 : (0 <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH16 : (0 <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval <> 0)) (PreH19 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH20 : (0 <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho ))) (PreH23 : (needle = (base + no ))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho ) + start ))) (PreH26 : (0 < base)) (PreH27 : ((base + length ) <= UINT_MAX)) (PreH28 : (gs_inputs bytes length ho hl no nl )) (PreH29 : (0 < nl)) (PreH30 : (0 <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH33 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ ((no + nl ) <= length) ”
.

Definition strstr_partial_solve_wit_13_pure_split_goal_8 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 <> 0)) (PreH7 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH8 : (retval_4 >= nl)) (PreH9 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH12 : (0 <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH16 : (0 <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval <> 0)) (PreH19 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH20 : (0 <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho ))) (PreH23 : (needle = (base + no ))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho ) + start ))) (PreH26 : (0 < base)) (PreH27 : ((base + length ) <= UINT_MAX)) (PreH28 : (gs_inputs bytes length ho hl no nl )) (PreH29 : (0 < nl)) (PreH30 : (0 <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH33 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (length <= INT_MAX) ”
.

Definition strstr_partial_solve_wit_13_pure_split_goal_9 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= UINT64_MAX)) (PreH2 : (retval_4 <= UINT64_MAX)) (PreH3 : (nl >= 0)) (PreH4 : (retval_4 >= 0)) (PreH5 : (nl <= 256)) (PreH6 : (retval_5 <> 0)) (PreH7 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH8 : (retval_4 >= nl)) (PreH9 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH12 : (0 <= retval_3)) (PreH13 : (retval_3 < 256)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH16 : (0 <= retval_2)) (PreH17 : (retval_2 < 256)) (PreH18 : (retval <> 0)) (PreH19 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH20 : (0 <= retval)) (PreH21 : (retval < 256)) (PreH22 : (haystack = (base + ho ))) (PreH23 : (needle = (base + no ))) (PreH24 : (ne = needle)) (PreH25 : (hs = ((base + ho ) + start ))) (PreH26 : (0 < base)) (PreH27 : ((base + length ) <= UINT_MAX)) (PreH28 : (gs_inputs bytes length ho hl no nl )) (PreH29 : (0 < nl)) (PreH30 : (0 <= start)) (PreH31 : (start < hl)) (PreH32 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH33 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
  **  ((( &( "hs_len" ) )) # UInt64  |-> retval_4)
  **  ((( &( "ne_len" ) )) # UInt64  |-> nl)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
|--
  “ (hp_inputs bytes length (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (((base + ho ) + start ) + ((-base) * sizeof(UCHAR))) ) no nl ) ”
.

Definition strstr_partial_solve_wit_13_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (start: Z) (haystack: Z) (needle: Z) (ne: Z) (hs: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (nl <= 256)) (PreH2 : (retval_5 <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 )) (PreH4 : (retval_4 >= nl)) (PreH5 : (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 )) (PreH6 : (retval_3 <> 0)) (PreH7 : (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0)))) (PreH8 : (0 <= retval_3)) (PreH9 : (retval_3 < 256)) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0)))) (PreH12 : (0 <= retval_2)) (PreH13 : (retval_2 < 256)) (PreH14 : (retval <> 0)) (PreH15 : (retval = ((@Znth Z) ((no + 1 )) (bytes) (0)))) (PreH16 : (0 <= retval)) (PreH17 : (retval < 256)) (PreH18 : (haystack = (base + ho ))) (PreH19 : (needle = (base + no ))) (PreH20 : (ne = needle)) (PreH21 : (hs = ((base + ho ) + start ))) (PreH22 : (0 < base)) (PreH23 : ((base + length ) <= UINT_MAX)) (PreH24 : (gs_inputs bytes length ho hl no nl )) (PreH25 : (0 < nl)) (PreH26 : (0 <= start)) (PreH27 : (start < hl)) (PreH28 : (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0)))) (PreH29 : (hp_no_match_before bytes ho hl no nl start )),
  (UCharArray.full base length bytes )
|--
  “ (hs = (base + ((hs + ((-base) * sizeof(UCHAR))) * sizeof(UCHAR) ) )) ”
  &&  “ (ne = (base + (no * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= (hs + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (0 <= no) ”
  &&  “ (nl <= retval_4) ”
  &&  “ (retval_4 <= ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) )) ”
  &&  “ (hp_cstring bytes (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) ) ”
  &&  “ (3 <= nl) ”
  &&  “ (nl <= 256) ”
  &&  “ (((hs + ((-base) * sizeof(UCHAR))) + ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) ) < length) ”
  &&  “ ((no + nl ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length (hs + ((-base) * sizeof(UCHAR))) ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) no nl ) ”
  &&  “ (nl <= 256) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) no nl retval_5 ) ”
  &&  “ (retval_4 >= nl) ”
  &&  “ (gs_probe ((ho + hl ) - (hs + ((-base) * sizeof(UCHAR))) ) (Z.lor nl 512) retval_4 ) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_3 = ((@Znth Z) ((no + 3 )) (bytes) (0))) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 < 256) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_2 = ((@Znth Z) ((no + 2 )) (bytes) (0))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 256) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = ((@Znth Z) ((no + 1 )) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (haystack = (base + ho )) ”
  &&  “ (needle = (base + no )) ”
  &&  “ (ne = needle) ”
  &&  “ (hs = ((base + ho ) + start )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  “ (0 < nl) ”
  &&  “ (0 <= start) ”
  &&  “ (start < hl) ”
  &&  “ (((@Znth Z) ((ho + start )) (bytes) (0)) = ((@Znth Z) (no) (bytes) (0))) ”
  &&  “ (hp_no_match_before bytes ho hl no nl start ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr_partial_solve_wit_13 := strstr_partial_solve_wit_13_pure -> strstr_partial_solve_wit_13_aux.

Module Type VC_Correct.


Axiom proof_of_gs_read_safety_wit_1 : gs_read_safety_wit_1.
Axiom proof_of_gs_read_entail_wit_1 : gs_read_entail_wit_1.
Axiom proof_of_gs_read_return_wit_1 : gs_read_return_wit_1.
Axiom proof_of_gs_read_partial_solve_wit_1 : gs_read_partial_solve_wit_1.
Axiom proof_of_strstr2_safety_wit_1 : strstr2_safety_wit_1.
Axiom proof_of_strstr2_safety_wit_2 : strstr2_safety_wit_2.
Axiom proof_of_strstr2_safety_wit_3 : strstr2_safety_wit_3.
Axiom proof_of_strstr2_safety_wit_4 : strstr2_safety_wit_4.
Axiom proof_of_strstr2_safety_wit_5 : strstr2_safety_wit_5.
Axiom proof_of_strstr2_safety_wit_6 : strstr2_safety_wit_6.
Axiom proof_of_strstr2_safety_wit_7 : strstr2_safety_wit_7.
Axiom proof_of_strstr2_safety_wit_8 : strstr2_safety_wit_8.
Axiom proof_of_strstr2_safety_wit_9 : strstr2_safety_wit_9.
Axiom proof_of_strstr2_safety_wit_10 : strstr2_safety_wit_10.
Axiom proof_of_strstr2_safety_wit_11 : strstr2_safety_wit_11.
Axiom proof_of_strstr2_safety_wit_12 : strstr2_safety_wit_12.
Axiom proof_of_strstr2_entail_wit_1 : strstr2_entail_wit_1.
Axiom proof_of_strstr2_entail_wit_2 : strstr2_entail_wit_2.
Axiom proof_of_strstr2_return_wit_1 : strstr2_return_wit_1.
Axiom proof_of_strstr2_return_wit_2 : strstr2_return_wit_2.
Axiom proof_of_strstr2_partial_solve_wit_1_pure : strstr2_partial_solve_wit_1_pure.
Axiom proof_of_strstr2_partial_solve_wit_1 : strstr2_partial_solve_wit_1.
Axiom proof_of_strstr2_partial_solve_wit_2_pure : strstr2_partial_solve_wit_2_pure.
Axiom proof_of_strstr2_partial_solve_wit_2 : strstr2_partial_solve_wit_2.
Axiom proof_of_strstr2_partial_solve_wit_3_pure : strstr2_partial_solve_wit_3_pure.
Axiom proof_of_strstr2_partial_solve_wit_3 : strstr2_partial_solve_wit_3.
Axiom proof_of_strstr2_partial_solve_wit_4_pure : strstr2_partial_solve_wit_4_pure.
Axiom proof_of_strstr2_partial_solve_wit_4 : strstr2_partial_solve_wit_4.
Axiom proof_of_strstr3_safety_wit_1 : strstr3_safety_wit_1.
Axiom proof_of_strstr3_safety_wit_2 : strstr3_safety_wit_2.
Axiom proof_of_strstr3_safety_wit_3 : strstr3_safety_wit_3.
Axiom proof_of_strstr3_safety_wit_4 : strstr3_safety_wit_4.
Axiom proof_of_strstr3_safety_wit_5 : strstr3_safety_wit_5.
Axiom proof_of_strstr3_safety_wit_6 : strstr3_safety_wit_6.
Axiom proof_of_strstr3_safety_wit_7 : strstr3_safety_wit_7.
Axiom proof_of_strstr3_safety_wit_8 : strstr3_safety_wit_8.
Axiom proof_of_strstr3_safety_wit_9 : strstr3_safety_wit_9.
Axiom proof_of_strstr3_safety_wit_10 : strstr3_safety_wit_10.
Axiom proof_of_strstr3_safety_wit_11 : strstr3_safety_wit_11.
Axiom proof_of_strstr3_safety_wit_12 : strstr3_safety_wit_12.
Axiom proof_of_strstr3_safety_wit_13 : strstr3_safety_wit_13.
Axiom proof_of_strstr3_safety_wit_14 : strstr3_safety_wit_14.
Axiom proof_of_strstr3_safety_wit_15 : strstr3_safety_wit_15.
Axiom proof_of_strstr3_safety_wit_16 : strstr3_safety_wit_16.
Axiom proof_of_strstr3_safety_wit_17 : strstr3_safety_wit_17.
Axiom proof_of_strstr3_entail_wit_1 : strstr3_entail_wit_1.
Axiom proof_of_strstr3_entail_wit_2 : strstr3_entail_wit_2.
Axiom proof_of_strstr3_return_wit_1 : strstr3_return_wit_1.
Axiom proof_of_strstr3_return_wit_2 : strstr3_return_wit_2.
Axiom proof_of_strstr3_partial_solve_wit_1_pure : strstr3_partial_solve_wit_1_pure.
Axiom proof_of_strstr3_partial_solve_wit_1 : strstr3_partial_solve_wit_1.
Axiom proof_of_strstr3_partial_solve_wit_2_pure : strstr3_partial_solve_wit_2_pure.
Axiom proof_of_strstr3_partial_solve_wit_2 : strstr3_partial_solve_wit_2.
Axiom proof_of_strstr3_partial_solve_wit_3_pure : strstr3_partial_solve_wit_3_pure.
Axiom proof_of_strstr3_partial_solve_wit_3 : strstr3_partial_solve_wit_3.
Axiom proof_of_strstr3_partial_solve_wit_4_pure : strstr3_partial_solve_wit_4_pure.
Axiom proof_of_strstr3_partial_solve_wit_4 : strstr3_partial_solve_wit_4.
Axiom proof_of_strstr3_partial_solve_wit_5_pure : strstr3_partial_solve_wit_5_pure.
Axiom proof_of_strstr3_partial_solve_wit_5 : strstr3_partial_solve_wit_5.
Axiom proof_of_strstr_safety_wit_1 : strstr_safety_wit_1.
Axiom proof_of_strstr_safety_wit_2 : strstr_safety_wit_2.
Axiom proof_of_strstr_safety_wit_3 : strstr_safety_wit_3.
Axiom proof_of_strstr_safety_wit_4 : strstr_safety_wit_4.
Axiom proof_of_strstr_safety_wit_5 : strstr_safety_wit_5.
Axiom proof_of_strstr_safety_wit_6 : strstr_safety_wit_6.
Axiom proof_of_strstr_safety_wit_7 : strstr_safety_wit_7.
Axiom proof_of_strstr_safety_wit_8 : strstr_safety_wit_8.
Axiom proof_of_strstr_safety_wit_9 : strstr_safety_wit_9.
Axiom proof_of_strstr_safety_wit_10 : strstr_safety_wit_10.
Axiom proof_of_strstr_safety_wit_11 : strstr_safety_wit_11.
Axiom proof_of_strstr_safety_wit_12 : strstr_safety_wit_12.
Axiom proof_of_strstr_entail_wit_1 : strstr_entail_wit_1.
Axiom proof_of_strstr_return_wit_1 : strstr_return_wit_1.
Axiom proof_of_strstr_return_wit_2 : strstr_return_wit_2.
Axiom proof_of_strstr_return_wit_3 : strstr_return_wit_3.
Axiom proof_of_strstr_return_wit_4 : strstr_return_wit_4.
Axiom proof_of_strstr_return_wit_5 : strstr_return_wit_5.
Axiom proof_of_strstr_return_wit_6 : strstr_return_wit_6.
Axiom proof_of_strstr_return_wit_7 : strstr_return_wit_7.
Axiom proof_of_strstr_return_wit_8 : strstr_return_wit_8.
Axiom proof_of_strstr_return_wit_9 : strstr_return_wit_9.
Axiom proof_of_strstr_partial_solve_wit_1_pure : strstr_partial_solve_wit_1_pure.
Axiom proof_of_strstr_partial_solve_wit_1 : strstr_partial_solve_wit_1.
Axiom proof_of_strstr_partial_solve_wit_2_pure : strstr_partial_solve_wit_2_pure.
Axiom proof_of_strstr_partial_solve_wit_2 : strstr_partial_solve_wit_2.
Axiom proof_of_strstr_partial_solve_wit_3_pure : strstr_partial_solve_wit_3_pure.
Axiom proof_of_strstr_partial_solve_wit_3 : strstr_partial_solve_wit_3.
Axiom proof_of_strstr_partial_solve_wit_4_pure : strstr_partial_solve_wit_4_pure.
Axiom proof_of_strstr_partial_solve_wit_4 : strstr_partial_solve_wit_4.
Axiom proof_of_strstr_partial_solve_wit_5_pure : strstr_partial_solve_wit_5_pure.
Axiom proof_of_strstr_partial_solve_wit_5 : strstr_partial_solve_wit_5.
Axiom proof_of_strstr_partial_solve_wit_6_pure : strstr_partial_solve_wit_6_pure.
Axiom proof_of_strstr_partial_solve_wit_6 : strstr_partial_solve_wit_6.
Axiom proof_of_strstr_partial_solve_wit_7_pure : strstr_partial_solve_wit_7_pure.
Axiom proof_of_strstr_partial_solve_wit_7 : strstr_partial_solve_wit_7.
Axiom proof_of_strstr_partial_solve_wit_8_pure : strstr_partial_solve_wit_8_pure.
Axiom proof_of_strstr_partial_solve_wit_8 : strstr_partial_solve_wit_8.
Axiom proof_of_strstr_partial_solve_wit_9_pure : strstr_partial_solve_wit_9_pure.
Axiom proof_of_strstr_partial_solve_wit_9 : strstr_partial_solve_wit_9.
Axiom proof_of_strstr_partial_solve_wit_10_pure : strstr_partial_solve_wit_10_pure.
Axiom proof_of_strstr_partial_solve_wit_10 : strstr_partial_solve_wit_10.
Axiom proof_of_strstr_partial_solve_wit_11_pure : strstr_partial_solve_wit_11_pure.
Axiom proof_of_strstr_partial_solve_wit_11 : strstr_partial_solve_wit_11.
Axiom proof_of_strstr_partial_solve_wit_12_pure : strstr_partial_solve_wit_12_pure.
Axiom proof_of_strstr_partial_solve_wit_12 : strstr_partial_solve_wit_12.
Axiom proof_of_strstr_partial_solve_wit_13_pure : strstr_partial_solve_wit_13_pure.
Axiom proof_of_strstr_partial_solve_wit_13 : strstr_partial_solve_wit_13.

End VC_Correct.
