From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.horspool_dynamic_lib.
Local Open Scope monad.
Local Open Scope sac.

(*----- Function hp_hash2 -----*)

Definition hp_hash2_safety_wit_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
  **  ((( &( "pointer" ) )) # Ptr  |-> pointer)
|--
  “ (256 <> 0) ”
.

Definition hp_hash2_safety_wit_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
  **  ((( &( "pointer" ) )) # Ptr  |-> pointer)
|--
  “ (3 <= 63) ”
  &&  “ (0 <= 3) ”
.

Definition hp_hash2_safety_wit_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
  **  ((( &( "pointer" ) )) # Ptr  |-> pointer)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition hp_hash2_safety_wit_4 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  ((( &( "pointer" ) )) # Ptr  |-> pointer)
  **  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hp_hash2_safety_wit_5 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
  **  ((( &( "pointer" ) )) # Ptr  |-> pointer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hp_hash2_safety_wit_6 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
  **  ((( &( "pointer" ) )) # Ptr  |-> pointer)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition hp_hash2_safety_wit_7 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
  **  ((( &( "pointer" ) )) # Ptr  |-> pointer)
|--
  “ (256 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 256) ”
.

Definition hp_hash2_entail_wit_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.full base length bytes )
|--
  “ (pointer = (base + (index * sizeof(UCHAR) ) )) ”
  &&  “ (1 <= index) ”
  &&  “ (index < length) ”
  &&  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.full base length bytes )
|--
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
).

Definition hp_hash2_entail_wit_1_split_goal_spatial :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.full base length bytes )
|--
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
.

Definition hp_hash2_return_wit_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
|--
  “ (((unsigned_last_nbits (((Znth (0 - (0 - index ) ) bytes 0) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - (0 - index ) ) bytes 0) 3)) (64)) )) (64)) % ( 256 ) ) = (hp_hash_at (bytes) (index))) ”
  &&  “ (0 <= ((unsigned_last_nbits (((Znth (0 - (0 - index ) ) bytes 0) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - (0 - index ) ) bytes 0) 3)) (64)) )) (64)) % ( 256 ) )) ”
  &&  “ (((unsigned_last_nbits (((Znth (0 - (0 - index ) ) bytes 0) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - (0 - index ) ) bytes 0) 3)) (64)) )) (64)) % ( 256 ) ) < 256) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
|--
  “ (((unsigned_last_nbits (((Znth (0 - (0 - index ) ) bytes 0) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - (0 - index ) ) bytes 0) 3)) (64)) )) (64)) % ( 256 ) ) < 256) ”
  &&  “ (0 <= ((unsigned_last_nbits (((Znth (0 - (0 - index ) ) bytes 0) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - (0 - index ) ) bytes 0) 3)) (64)) )) (64)) % ( 256 ) )) ”
  &&  “ (((unsigned_last_nbits (((Znth (0 - (0 - index ) ) bytes 0) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - (0 - index ) ) bytes 0) 3)) (64)) )) (64)) % ( 256 ) ) = (hp_hash_at (bytes) (index))) ”
  &&  (UCharArray.full base length bytes )
).

Definition hp_hash2_return_wit_1_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
|--
  “ (((unsigned_last_nbits (((Znth (0 - (0 - index ) ) bytes 0) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - (0 - index ) ) bytes 0) 3)) (64)) )) (64)) % ( 256 ) ) < 256) ”
.

Definition hp_hash2_return_wit_1_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
|--
  “ (0 <= ((unsigned_last_nbits (((Znth (0 - (0 - index ) ) bytes 0) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - (0 - index ) ) bytes 0) 3)) (64)) )) (64)) % ( 256 ) )) ”
.

Definition hp_hash2_return_wit_1_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
|--
  “ (((unsigned_last_nbits (((Znth (0 - (0 - index ) ) bytes 0) - (unsigned_last_nbits ((Z.shiftl (Znth ((-1) - (0 - index ) ) bytes 0) 3)) (64)) )) (64)) % ( 256 ) ) = (hp_hash_at (bytes) (index))) ”
.

Definition hp_hash2_return_wit_1_split_goal_spatial :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
|--
  (UCharArray.full base length bytes )
.

Definition hp_hash2_partial_solve_wit_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
|--
  “ (pointer = (base + (index * sizeof(UCHAR) ) )) ”
  &&  “ (1 <= index) ”
  &&  “ (index < length) ”
  &&  (((pointer + (0 * sizeof(UCHAR)))) # UChar  |-> (Znth (0 - (0 - index ) ) bytes 0))
  **  (UCharArray.missing_i pointer 0 (0 - index ) (length - index ) bytes )
.

Definition hp_hash2_partial_solve_wit_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (index: Z) (pointer: Z)  (PreH1 : (pointer = (base + (index * sizeof(UCHAR) ) ))) (PreH2 : (1 <= index)) (PreH3 : (index < length)),
  (UCharArray.seg pointer (0 - index ) (length - index ) bytes )
|--
  “ (pointer = (base + (index * sizeof(UCHAR) ) )) ”
  &&  “ (1 <= index) ”
  &&  “ (index < length) ”
  &&  (((pointer + ((-1) * sizeof(UCHAR)))) # UChar  |-> (Znth ((-1) - (0 - index ) ) bytes 0))
  **  (UCharArray.missing_i pointer (-1) (0 - index ) (length - index ) bytes )
.

(*----- Function horspool_memmem_refinement -----*)

Definition horspool_memmem_refinement_safety_wit_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z)  (PreH1 : (hs_len < ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : (hp_cstring bytes hayoff haylen )) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )),
  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  (UCharArray.full base length bytes )
|--
  “ False ”
.

Definition horspool_memmem_refinement_safety_wit_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z)  (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : (hp_cstring bytes hayoff haylen )) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )),
  ((( &( "shift1" ) )) # UInt64  |->_)
  **  ((( &( "tmp" ) )) # UInt64  |-> 0)
  **  (UCharArray.undef_full ( &( "shift" ) ) 256 )
  **  ((( &( "search_end" ) )) # Ptr  |-> (haystack + ((hs_len + (-ne_len) ) * sizeof(UCHAR))))
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition horspool_memmem_refinement_safety_wit_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z)  (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : (hp_cstring bytes hayoff haylen )) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )),
  ((( &( "tmp" ) )) # UInt64  |->_)
  **  (UCharArray.undef_full ( &( "shift" ) ) 256 )
  **  ((( &( "search_end" ) )) # Ptr  |-> (haystack + ((hs_len + (-ne_len) ) * sizeof(UCHAR))))
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition horspool_memmem_refinement_safety_wit_4 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z)  (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : (hp_cstring bytes hayoff haylen )) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )),
  ((( &( "m1" ) )) # UInt64  |->_)
  **  ((( &( "shift1" ) )) # UInt64  |-> 0)
  **  ((( &( "tmp" ) )) # UInt64  |-> 0)
  **  (UCharArray.undef_full ( &( "shift" ) ) 256 )
  **  ((( &( "search_end" ) )) # Ptr  |-> (haystack + ((hs_len + (-ne_len) ) * sizeof(UCHAR))))
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  (UCharArray.full base length bytes )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition horspool_memmem_refinement_safety_wit_5 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z)  (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : (hp_cstring bytes hayoff haylen )) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )),
  ((( &( "offset" ) )) # UInt64  |->_)
  **  ((( &( "m1" ) )) # UInt64  |-> (ne_len - 1 ))
  **  ((( &( "shift1" ) )) # UInt64  |-> 0)
  **  ((( &( "tmp" ) )) # UInt64  |-> 0)
  **  (UCharArray.undef_full ( &( "shift" ) ) 256 )
  **  ((( &( "search_end" ) )) # Ptr  |-> (haystack + ((hs_len + (-ne_len) ) * sizeof(UCHAR))))
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition horspool_memmem_refinement_safety_wit_6 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z)  (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : (hp_cstring bytes hayoff haylen )) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )),
  ((( &( "offset" ) )) # UInt64  |-> 0)
  **  ((( &( "m1" ) )) # UInt64  |-> (ne_len - 1 ))
  **  ((( &( "shift1" ) )) # UInt64  |-> 0)
  **  ((( &( "tmp" ) )) # UInt64  |-> 0)
  **  (UCharArray.undef_full ( &( "shift" ) ) 256 )
  **  ((( &( "search_end" ) )) # Ptr  |-> (haystack + ((hs_len + (-ne_len) ) * sizeof(UCHAR))))
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition horspool_memmem_refinement_safety_wit_7 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z)  (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : (hp_cstring bytes hayoff haylen )) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )),
  ((( &( "offset" ) )) # UInt64  |-> 0)
  **  ((( &( "m1" ) )) # UInt64  |-> (ne_len - 1 ))
  **  ((( &( "shift1" ) )) # UInt64  |-> 0)
  **  ((( &( "tmp" ) )) # UInt64  |-> 0)
  **  (UCharArray.undef_full ( &( "shift" ) ) 256 )
  **  ((( &( "search_end" ) )) # Ptr  |-> (haystack + ((hs_len + (-ne_len) ) * sizeof(UCHAR))))
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  (UCharArray.full base length bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition horspool_memmem_refinement_safety_wit_8 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z)  (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : (hp_cstring bytes hayoff haylen )) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )),
  ((( &( "offset" ) )) # UInt64  |-> 0)
  **  ((( &( "m1" ) )) # UInt64  |-> (ne_len - 1 ))
  **  ((( &( "shift1" ) )) # UInt64  |-> 0)
  **  ((( &( "tmp" ) )) # UInt64  |-> 0)
  **  (UCharArray.undef_full ( &( "shift" ) ) 256 )
  **  ((( &( "search_end" ) )) # Ptr  |-> (haystack + ((hs_len + (-ne_len) ) * sizeof(UCHAR))))
  **  ((( &( "ne" ) )) # Ptr  |-> needle)
  **  ((( &( "hs" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  (UCharArray.full base length bytes )
|--
  “ (256 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 256) ”
.

Definition horspool_memmem_refinement_safety_wit_9 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (tmp: Z) (shift1: Z)  (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (0 <= hayoff)) (PreH6 : (0 <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= haylen)) (PreH11 : (hp_cstring bytes hayoff haylen )) (PreH12 : ((hayoff + haylen ) < length)) (PreH13 : ((needleoff + ne_len ) <= length)) (PreH14 : (length <= INT_MAX)) (PreH15 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH16 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH17 : (ne = needle)) (PreH18 : (m1 = (ne_len - 1 ))) (PreH19 : (2 <= m1)) (PreH20 : (m1 <= 255)) (PreH21 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH22 : (hs = haystack)) (PreH23 : (offset = 0)) (PreH24 : (tmp = 0)) (PreH25 : (shift1 = 0)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 ((@repeat_Z Z) (0) (256)) )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition horspool_memmem_refinement_safety_wit_10 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z) (retval: Z)  (PreH1 : (retval = (hp_hash_at (bytes) ((needleoff + i ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i < m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (0 <= hayoff)) (PreH10 : (0 <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hs = haystack)) (PreH27 : (offset = 0)) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : (hp_table_prefix bytes needleoff i table )) (PreH31 : (tmp = 0)) (PreH32 : (shift1 = 0)),
  (UCharArray.full ( &( "shift" ) ) 256 ((@replace_Znth Z) (retval) (i) (table)) )
  **  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition horspool_memmem_refinement_safety_wit_11 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z) (retval: Z)  (PreH1 : (retval = (hp_hash_at (bytes) ((needleoff + i ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i < m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (0 <= hayoff)) (PreH10 : (0 <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hs = haystack)) (PreH27 : (offset = 0)) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : (hp_table_prefix bytes needleoff i table )) (PreH31 : (tmp = 0)) (PreH32 : (shift1 = 0)),
  (UCharArray.full ( &( "shift" ) ) 256 ((@replace_Znth Z) (retval) (i) (table)) )
  **  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition horspool_memmem_refinement_safety_wit_12 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (0 <= hayoff)) (PreH6 : (0 <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : (hp_cstring bytes hayoff haylen )) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1 ))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH23 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : (hp_filter_offset m1 offset )) (PreH27 : (0 <= position)) (PreH28 : (position <= known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH30 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH31 : (0 <= tmp)) (PreH32 : (tmp <= m1)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition horspool_memmem_refinement_safety_wit_13 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (hs > search_end)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : (hp_cstring bytes hayoff haylen )) (PreH14 : ((hayoff + haylen ) < length)) (PreH15 : ((needleoff + ne_len ) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH18 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1 ))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH24 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : (hp_filter_offset m1 offset )) (PreH28 : (0 <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH31 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH32 : (0 <= tmp)) (PreH33 : (tmp <= m1)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition horspool_memmem_refinement_safety_wit_14 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (hs > search_end)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : (hp_cstring bytes hayoff haylen )) (PreH14 : ((hayoff + haylen ) < length)) (PreH15 : ((needleoff + ne_len ) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH18 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1 ))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH24 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : (hp_filter_offset m1 offset )) (PreH28 : (0 <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH31 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH32 : (0 <= tmp)) (PreH33 : (tmp <= m1)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (2048 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2048) ”
.

Definition horspool_memmem_refinement_safety_wit_15 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (hs > (search_end + (retval * sizeof(UCHAR))))) (PreH2 : (hp_probe_result haylen (search_end + (((m1 + 1 ) + (-haystack) ) * sizeof(UCHAR))) 2048 retval )) (PreH3 : (hs > search_end)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (0 <= hayoff)) (PreH9 : (0 <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : (hp_filter_offset m1 offset )) (PreH30 : (0 <= position)) (PreH31 : (position <= known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH33 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH34 : (0 <= tmp)) (PreH35 : (tmp <= m1)),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> (search_end + (retval * sizeof(UCHAR))))
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition horspool_memmem_refinement_safety_wit_16 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (m1: Z) (ne: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (0 <= hayoff)) (PreH6 : (0 <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : (hp_cstring bytes hayoff haylen )) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X )) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1 ))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH23 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : (hp_filter_offset m1 offset )) (PreH27 : (m1 <= position)) (PreH28 : (position < known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH30 : (0 <= tmp)) (PreH31 : (tmp <= m1)) (PreH32 : (tmp = (Znth (hp_hash_at (bytes) ((hayoff + position ))) table 0))) (PreH33 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) )),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition horspool_memmem_refinement_safety_wit_17 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp >= m1)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : (hp_cstring bytes hayoff haylen )) (PreH14 : ((hayoff + haylen ) < length)) (PreH15 : ((needleoff + ne_len ) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH18 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1 ))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH24 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : (hp_filter_offset m1 offset )) (PreH28 : (0 <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH31 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH32 : (0 <= tmp)) (PreH33 : (tmp <= m1)) (PreH34 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (15 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 15) ”
.

Definition horspool_memmem_refinement_safety_wit_18 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (m1 >= 15)) (PreH2 : (tmp >= m1)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (0 <= hayoff)) (PreH8 : (0 <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : (hp_cstring bytes hayoff haylen )) (PreH15 : ((hayoff + haylen ) < length)) (PreH16 : ((needleoff + ne_len ) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH19 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1 ))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH25 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : (hp_filter_offset m1 offset )) (PreH29 : (0 <= position)) (PreH30 : (position <= known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH32 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH33 : (0 <= tmp)) (PreH34 : (tmp <= m1)) (PreH35 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition horspool_memmem_refinement_safety_wit_19 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH2 : (INT_MIN <= retval)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (m1 >= 15)) (PreH5 : (tmp >= m1)) (PreH6 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH7 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH8 : (0 < base)) (PreH9 : ((base + length ) <= UINT_MAX)) (PreH10 : (0 <= hayoff)) (PreH11 : (0 <= needleoff)) (PreH12 : (3 <= ne_len)) (PreH13 : (ne_len <= 256)) (PreH14 : (ne_len <= hs_len)) (PreH15 : (hs_len <= known)) (PreH16 : (known <= haylen)) (PreH17 : (hp_cstring bytes hayoff haylen )) (PreH18 : ((hayoff + haylen ) < length)) (PreH19 : ((needleoff + ne_len ) <= length)) (PreH20 : (length <= INT_MAX)) (PreH21 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH22 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH23 : (ne = needle)) (PreH24 : (m1 = (ne_len - 1 ))) (PreH25 : (2 <= m1)) (PreH26 : (m1 <= 255)) (PreH27 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH28 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH29 : (1 <= shift1)) (PreH30 : (shift1 <= m1)) (PreH31 : (hp_filter_offset m1 offset )) (PreH32 : (0 <= position)) (PreH33 : (position <= known)) (PreH34 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH35 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH36 : (0 <= tmp)) (PreH37 : (tmp <= m1)) (PreH38 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition horspool_memmem_refinement_safety_wit_20 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval )) (PreH2 : (INT_MIN <= retval)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (m1 < 15)) (PreH5 : (tmp >= m1)) (PreH6 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH7 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH8 : (0 < base)) (PreH9 : ((base + length ) <= UINT_MAX)) (PreH10 : (0 <= hayoff)) (PreH11 : (0 <= needleoff)) (PreH12 : (3 <= ne_len)) (PreH13 : (ne_len <= 256)) (PreH14 : (ne_len <= hs_len)) (PreH15 : (hs_len <= known)) (PreH16 : (known <= haylen)) (PreH17 : (hp_cstring bytes hayoff haylen )) (PreH18 : ((hayoff + haylen ) < length)) (PreH19 : ((needleoff + ne_len ) <= length)) (PreH20 : (length <= INT_MAX)) (PreH21 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH22 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH23 : (ne = needle)) (PreH24 : (m1 = (ne_len - 1 ))) (PreH25 : (2 <= m1)) (PreH26 : (m1 <= 255)) (PreH27 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH28 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH29 : (1 <= shift1)) (PreH30 : (shift1 <= m1)) (PreH31 : (hp_filter_offset m1 offset )) (PreH32 : (0 <= position)) (PreH33 : (position <= known)) (PreH34 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH35 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH36 : (0 <= tmp)) (PreH37 : (tmp <= m1)) (PreH38 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition horspool_memmem_refinement_safety_wit_21 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z) (retval_2: Z)  (PreH1 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2 )) (PreH2 : (INT_MIN <= retval_2)) (PreH3 : (retval_2 <= INT_MAX)) (PreH4 : (retval = 0)) (PreH5 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH6 : (INT_MIN <= retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (m1 >= 15)) (PreH9 : (tmp >= m1)) (PreH10 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH11 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH12 : (0 < base)) (PreH13 : ((base + length ) <= UINT_MAX)) (PreH14 : (0 <= hayoff)) (PreH15 : (0 <= needleoff)) (PreH16 : (3 <= ne_len)) (PreH17 : (ne_len <= 256)) (PreH18 : (ne_len <= hs_len)) (PreH19 : (hs_len <= known)) (PreH20 : (known <= haylen)) (PreH21 : (hp_cstring bytes hayoff haylen )) (PreH22 : ((hayoff + haylen ) < length)) (PreH23 : ((needleoff + ne_len ) <= length)) (PreH24 : (length <= INT_MAX)) (PreH25 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH26 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH27 : (ne = needle)) (PreH28 : (m1 = (ne_len - 1 ))) (PreH29 : (2 <= m1)) (PreH30 : (m1 <= 255)) (PreH31 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH32 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH33 : (1 <= shift1)) (PreH34 : (shift1 <= m1)) (PreH35 : (hp_filter_offset m1 offset )) (PreH36 : (0 <= position)) (PreH37 : (position <= known)) (PreH38 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH39 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH40 : (0 <= tmp)) (PreH41 : (tmp <= m1)) (PreH42 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition horspool_memmem_refinement_safety_wit_22 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 < 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (0 <= hayoff)) (PreH12 : (0 <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : (hp_cstring bytes hayoff haylen )) (PreH19 : ((hayoff + haylen ) < length)) (PreH20 : ((needleoff + ne_len ) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH23 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1 ))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH29 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : (hp_filter_offset m1 offset )) (PreH33 : (0 <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH36 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH37 : (0 <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition horspool_memmem_refinement_safety_wit_23 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (offset >= 8)) (PreH2 : (retval <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (m1 < 15)) (PreH7 : (tmp >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (0 <= hayoff)) (PreH13 : (0 <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= known)) (PreH18 : (known <= haylen)) (PreH19 : (hp_cstring bytes hayoff haylen )) (PreH20 : ((hayoff + haylen ) < length)) (PreH21 : ((needleoff + ne_len ) <= length)) (PreH22 : (length <= INT_MAX)) (PreH23 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH24 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH25 : (ne = needle)) (PreH26 : (m1 = (ne_len - 1 ))) (PreH27 : (2 <= m1)) (PreH28 : (m1 <= 255)) (PreH29 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH30 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH31 : (1 <= shift1)) (PreH32 : (shift1 <= m1)) (PreH33 : (hp_filter_offset m1 offset )) (PreH34 : (0 <= position)) (PreH35 : (position <= known)) (PreH36 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH37 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH38 : (0 <= tmp)) (PreH39 : (tmp <= m1)) (PreH40 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition horspool_memmem_refinement_safety_wit_24 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (offset < 8)) (PreH2 : (retval <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (m1 < 15)) (PreH7 : (tmp >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (0 <= hayoff)) (PreH13 : (0 <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= known)) (PreH18 : (known <= haylen)) (PreH19 : (hp_cstring bytes hayoff haylen )) (PreH20 : ((hayoff + haylen ) < length)) (PreH21 : ((needleoff + ne_len ) <= length)) (PreH22 : (length <= INT_MAX)) (PreH23 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH24 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH25 : (ne = needle)) (PreH26 : (m1 = (ne_len - 1 ))) (PreH27 : (2 <= m1)) (PreH28 : (m1 <= 255)) (PreH29 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH30 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH31 : (1 <= shift1)) (PreH32 : (shift1 <= m1)) (PreH33 : (hp_filter_offset m1 offset )) (PreH34 : (0 <= position)) (PreH35 : (position <= known)) (PreH36 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH37 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH38 : (0 <= tmp)) (PreH39 : (tmp <= m1)) (PreH40 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition horspool_memmem_refinement_safety_wit_25 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2 )) (PreH3 : (INT_MIN <= retval_2)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : (retval = 0)) (PreH6 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH7 : (INT_MIN <= retval)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (m1 >= 15)) (PreH10 : (tmp >= m1)) (PreH11 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH12 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (0 <= hayoff)) (PreH16 : (0 <= needleoff)) (PreH17 : (3 <= ne_len)) (PreH18 : (ne_len <= 256)) (PreH19 : (ne_len <= hs_len)) (PreH20 : (hs_len <= known)) (PreH21 : (known <= haylen)) (PreH22 : (hp_cstring bytes hayoff haylen )) (PreH23 : ((hayoff + haylen ) < length)) (PreH24 : ((needleoff + ne_len ) <= length)) (PreH25 : (length <= INT_MAX)) (PreH26 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH27 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH28 : (ne = needle)) (PreH29 : (m1 = (ne_len - 1 ))) (PreH30 : (2 <= m1)) (PreH31 : (m1 <= 255)) (PreH32 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH33 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH34 : (1 <= shift1)) (PreH35 : (shift1 <= m1)) (PreH36 : (hp_filter_offset m1 offset )) (PreH37 : (0 <= position)) (PreH38 : (position <= known)) (PreH39 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH40 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH41 : (0 <= tmp)) (PreH42 : (tmp <= m1)) (PreH43 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition horspool_memmem_refinement_safety_wit_26 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z) (retval_2: Z)  (PreH1 : (offset >= 8)) (PreH2 : (retval_2 <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : (retval = 0)) (PreH7 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH8 : (INT_MIN <= retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (m1 >= 15)) (PreH11 : (tmp >= m1)) (PreH12 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH13 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH14 : (0 < base)) (PreH15 : ((base + length ) <= UINT_MAX)) (PreH16 : (0 <= hayoff)) (PreH17 : (0 <= needleoff)) (PreH18 : (3 <= ne_len)) (PreH19 : (ne_len <= 256)) (PreH20 : (ne_len <= hs_len)) (PreH21 : (hs_len <= known)) (PreH22 : (known <= haylen)) (PreH23 : (hp_cstring bytes hayoff haylen )) (PreH24 : ((hayoff + haylen ) < length)) (PreH25 : ((needleoff + ne_len ) <= length)) (PreH26 : (length <= INT_MAX)) (PreH27 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH28 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH29 : (ne = needle)) (PreH30 : (m1 = (ne_len - 1 ))) (PreH31 : (2 <= m1)) (PreH32 : (m1 <= 255)) (PreH33 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH34 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH35 : (1 <= shift1)) (PreH36 : (shift1 <= m1)) (PreH37 : (hp_filter_offset m1 offset )) (PreH38 : (0 <= position)) (PreH39 : (position <= known)) (PreH40 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH41 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH42 : (0 <= tmp)) (PreH43 : (tmp <= m1)) (PreH44 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition horspool_memmem_refinement_safety_wit_27 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z) (retval_2: Z)  (PreH1 : (offset < 8)) (PreH2 : (retval_2 <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : (retval = 0)) (PreH7 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH8 : (INT_MIN <= retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (m1 >= 15)) (PreH11 : (tmp >= m1)) (PreH12 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH13 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH14 : (0 < base)) (PreH15 : ((base + length ) <= UINT_MAX)) (PreH16 : (0 <= hayoff)) (PreH17 : (0 <= needleoff)) (PreH18 : (3 <= ne_len)) (PreH19 : (ne_len <= 256)) (PreH20 : (ne_len <= hs_len)) (PreH21 : (hs_len <= known)) (PreH22 : (known <= haylen)) (PreH23 : (hp_cstring bytes hayoff haylen )) (PreH24 : ((hayoff + haylen ) < length)) (PreH25 : ((needleoff + ne_len ) <= length)) (PreH26 : (length <= INT_MAX)) (PreH27 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH28 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH29 : (ne = needle)) (PreH30 : (m1 = (ne_len - 1 ))) (PreH31 : (2 <= m1)) (PreH32 : (m1 <= 255)) (PreH33 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH34 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH35 : (1 <= shift1)) (PreH36 : (shift1 <= m1)) (PreH37 : (hp_filter_offset m1 offset )) (PreH38 : (0 <= position)) (PreH39 : (position <= known)) (PreH40 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH41 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH42 : (0 <= tmp)) (PreH43 : (tmp <= m1)) (PreH44 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition horspool_memmem_refinement_entail_wit_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (retval: Z)  (PreH1 : (retval = (( &( "shift" ) ) + (0 * sizeof(UCHAR))))) (PreH2 : (hs_len >= ne_len)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (0 <= hayoff)) (PreH8 : (0 <= needleoff)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= haylen)) (PreH11 : (hp_cstring bytes hayoff haylen )) (PreH12 : (3 <= ne_len)) (PreH13 : (ne_len <= 256)) (PreH14 : ((hayoff + haylen ) < length)) (PreH15 : ((needleoff + ne_len ) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH18 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )),
  (UCharArray.full ( &( "shift" ) ) 256 ((@repeat_Z Z) (0) (256)) )
  **  (UCharArray.full base length bytes )
|--
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X ) ”
  &&  “ (needle = needle) ”
  &&  “ ((ne_len - 1 ) = (ne_len - 1 )) ”
  &&  “ (2 <= (ne_len - 1 )) ”
  &&  “ ((ne_len - 1 ) <= 255) ”
  &&  “ ((haystack + ((hs_len + (-ne_len) ) * sizeof(UCHAR))) = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (haystack = haystack) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 ((@repeat_Z Z) (0) (256)) )
.

Definition horspool_memmem_refinement_entail_wit_2 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (tmp: Z) (shift1: Z)  (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (0 <= hayoff)) (PreH6 : (0 <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= haylen)) (PreH11 : (hp_cstring bytes hayoff haylen )) (PreH12 : ((hayoff + haylen ) < length)) (PreH13 : ((needleoff + ne_len ) <= length)) (PreH14 : (length <= INT_MAX)) (PreH15 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH16 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH17 : (ne = needle)) (PreH18 : (m1 = (ne_len - 1 ))) (PreH19 : (2 <= m1)) (PreH20 : (m1 <= 255)) (PreH21 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH22 : (hs = haystack)) (PreH23 : (offset = 0)) (PreH24 : (tmp = 0)) (PreH25 : (shift1 = 0)),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 ((@repeat_Z Z) (0) (256)) )
|--
  EX (table: (@list Z)) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hs = haystack) ”
  &&  “ (offset = 0) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= m1) ”
  &&  “ (hp_table_prefix bytes needleoff 1 table ) ”
  &&  “ (tmp = 0) ”
  &&  “ (shift1 = 0) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (tmp: Z) (shift1: Z)  (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (0 <= hayoff)) (PreH6 : (0 <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= haylen)) (PreH11 : (hp_cstring bytes hayoff haylen )) (PreH12 : ((hayoff + haylen ) < length)) (PreH13 : ((needleoff + ne_len ) <= length)) (PreH14 : (length <= INT_MAX)) (PreH15 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH16 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH17 : (ne = needle)) (PreH18 : (m1 = (ne_len - 1 ))) (PreH19 : (2 <= m1)) (PreH20 : (m1 <= 255)) (PreH21 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH22 : (hs = haystack)) (PreH23 : (offset = 0)) (PreH24 : (tmp = 0)) (PreH25 : (shift1 = 0)),
  TT && emp 
|--
  “ (hp_table_prefix bytes needleoff 1 ((@repeat_Z Z) (0) (256)) ) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_2_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (tmp: Z) (shift1: Z)  (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (0 <= hayoff)) (PreH6 : (0 <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= haylen)) (PreH11 : (hp_cstring bytes hayoff haylen )) (PreH12 : ((hayoff + haylen ) < length)) (PreH13 : ((needleoff + ne_len ) <= length)) (PreH14 : (length <= INT_MAX)) (PreH15 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH16 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH17 : (ne = needle)) (PreH18 : (m1 = (ne_len - 1 ))) (PreH19 : (2 <= m1)) (PreH20 : (m1 <= 255)) (PreH21 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH22 : (hs = haystack)) (PreH23 : (offset = 0)) (PreH24 : (tmp = 0)) (PreH25 : (shift1 = 0)),
  (hp_table_prefix bytes needleoff 1 ((@repeat_Z Z) (0) (256)) )
.

Definition horspool_memmem_refinement_entail_wit_3 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z) (retval: Z)  (PreH1 : (retval = (hp_hash_at (bytes) ((needleoff + i ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i < m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (0 <= hayoff)) (PreH10 : (0 <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hs = haystack)) (PreH27 : (offset = 0)) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : (hp_table_prefix bytes needleoff i table )) (PreH31 : (tmp = 0)) (PreH32 : (shift1 = 0)),
  (UCharArray.full ( &( "shift" ) ) 256 ((@replace_Znth Z) (retval) (i) (table)) )
  **  (UCharArray.full base length bytes )
|--
  EX (table_2: (@list Z)) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hs = haystack) ”
  &&  “ (offset = 0) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m1) ”
  &&  “ (hp_table_prefix bytes needleoff (i + 1 ) table_2 ) ”
  &&  “ (tmp = 0) ”
  &&  “ (shift1 = 0) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z) (retval: Z)  (PreH1 : (retval = (hp_hash_at (bytes) ((needleoff + i ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i < m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (0 <= hayoff)) (PreH10 : (0 <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hs = haystack)) (PreH27 : (offset = 0)) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : (hp_table_prefix bytes needleoff i table )) (PreH31 : (tmp = 0)) (PreH32 : (shift1 = 0)),
  TT && emp 
|--
  “ (hp_table_prefix bytes needleoff (i + 1 ) ((@replace_Znth Z) (retval) (i) (table)) ) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_3_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z) (retval: Z)  (PreH1 : (retval = (hp_hash_at (bytes) ((needleoff + i ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i < m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (0 <= hayoff)) (PreH10 : (0 <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hs = haystack)) (PreH27 : (offset = 0)) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : (hp_table_prefix bytes needleoff i table )) (PreH31 : (tmp = 0)) (PreH32 : (shift1 = 0)),
  (hp_table_prefix bytes needleoff (i + 1 ) ((@replace_Znth Z) (retval) (i) (table)) )
.

Definition horspool_memmem_refinement_entail_wit_4 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (hp_hash_at (bytes) ((needleoff + m1 ))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = (hp_hash_at (bytes) ((needleoff + m1 ))))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (i >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (0 <= hayoff)) (PreH13 : (0 <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= haylen)) (PreH18 : (hp_cstring bytes hayoff haylen )) (PreH19 : ((hayoff + haylen ) < length)) (PreH20 : ((needleoff + ne_len ) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH23 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1 ))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH29 : (hs = haystack)) (PreH30 : (offset = 0)) (PreH31 : (1 <= i)) (PreH32 : (i <= m1)) (PreH33 : (hp_table_prefix bytes needleoff i table )) (PreH34 : (tmp = 0)) (PreH35 : (shift1 = 0)),
  (UCharArray.full ( &( "shift" ) ) 256 ((@replace_Znth Z) (retval_2) (m1) (table)) )
  **  (UCharArray.full base length bytes )
|--
  EX (table_2: (@list Z))  (position: Z)  (known: Z) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known) ”
  &&  “ (known <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table_2 (unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table 0)) (64)) )) (64)) ) ”
  &&  “ (1 <= (unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table 0)) (64)) )) (64))) ”
  &&  “ ((unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table 0)) (64)) )) (64)) <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= known) ”
  &&  “ (hs = (haystack + ((position * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position ) ”
  &&  “ (0 <= tmp) ”
  &&  “ (tmp <= m1) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (hp_hash_at (bytes) ((needleoff + m1 ))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = (hp_hash_at (bytes) ((needleoff + m1 ))))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (i >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (0 <= hayoff)) (PreH13 : (0 <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= haylen)) (PreH18 : (hp_cstring bytes hayoff haylen )) (PreH19 : ((hayoff + haylen ) < length)) (PreH20 : ((needleoff + ne_len ) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH23 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1 ))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH29 : (hs = haystack)) (PreH30 : (offset = 0)) (PreH31 : (1 <= i)) (PreH32 : (i <= m1)) (PreH33 : (hp_table_prefix bytes needleoff i table )) (PreH34 : (tmp = 0)) (PreH35 : (shift1 = 0)),
  TT && emp 
|--
  EX (position: Z)  (known: Z) ,
  “ (hs_len <= known) ”
  &&  “ (known <= haylen) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X ) ”
  &&  “ ((haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + (((known - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len ((@replace_Znth Z) ((hp_hash_at (bytes) ((needleoff + (ne_len - 1 ) )))) ((ne_len - 1 )) (table)) (unsigned_last_nbits (((ne_len - 1 ) - (unsigned_last_nbits ((Znth (hp_hash_at (bytes) ((needleoff + (ne_len - 1 ) ))) table 0)) (64)) )) (64)) ) ”
  &&  “ (1 <= (unsigned_last_nbits (((ne_len - 1 ) - (unsigned_last_nbits ((Znth (hp_hash_at (bytes) ((needleoff + (ne_len - 1 ) ))) table 0)) (64)) )) (64))) ”
  &&  “ ((unsigned_last_nbits (((ne_len - 1 ) - (unsigned_last_nbits ((Znth (hp_hash_at (bytes) ((needleoff + (ne_len - 1 ) ))) table 0)) (64)) )) (64)) <= (ne_len - 1 )) ”
  &&  “ (hp_filter_offset (ne_len - 1 ) 0 ) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= known) ”
  &&  “ (haystack = ((base + (hayoff * sizeof(UCHAR) ) ) + ((position * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (ne_len - 1 )) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_5_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (hs <= (search_end + (retval * sizeof(UCHAR))))) (PreH2 : (hp_probe_result haylen (search_end + (((m1 + 1 ) + (-haystack) ) * sizeof(UCHAR))) 2048 retval )) (PreH3 : (hs > search_end)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (0 <= hayoff)) (PreH9 : (0 <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : (hp_filter_offset m1 offset )) (PreH30 : (0 <= position)) (PreH31 : (position <= known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH33 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH34 : (0 <= tmp)) (PreH35 : (tmp <= m1)),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  EX (table_2: (@list Z))  (position_2: Z)  (known_2: Z) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ ((search_end + (retval * sizeof(UCHAR))) = (haystack + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table_2 shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (0 <= position_2) ”
  &&  “ ((position_2 + ne_len ) <= known_2) ”
  &&  “ (hs = (haystack + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (0 <= tmp) ”
  &&  “ (tmp <= m1) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (hs <= (search_end + (retval * sizeof(UCHAR))))) (PreH2 : (hp_probe_result haylen (search_end + (((m1 + 1 ) + (-haystack) ) * sizeof(UCHAR))) 2048 retval )) (PreH3 : (hs > search_end)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (0 <= hayoff)) (PreH9 : (0 <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : (hp_filter_offset m1 offset )) (PreH30 : (0 <= position)) (PreH31 : (position <= known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH33 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH34 : (0 <= tmp)) (PreH35 : (tmp <= m1)),
  TT && emp 
|--
  EX (position_2: Z)  (known_2: Z) ,
  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X ) ”
  &&  “ (((haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)) + (retval * sizeof(UCHAR))) = ((base + (hayoff * sizeof(UCHAR) ) ) + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (0 <= position_2) ”
  &&  “ ((position_2 + ne_len ) <= known_2) ”
  &&  “ ((haystack + ((position * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_5_2 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (hs <= search_end)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : (hp_cstring bytes hayoff haylen )) (PreH14 : ((hayoff + haylen ) < length)) (PreH15 : ((needleoff + ne_len ) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH18 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1 ))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH24 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : (hp_filter_offset m1 offset )) (PreH28 : (0 <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH31 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH32 : (0 <= tmp)) (PreH33 : (tmp <= m1)),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  EX (table_2: (@list Z))  (position_2: Z)  (known_2: Z) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table_2 shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (0 <= position_2) ”
  &&  “ ((position_2 + ne_len ) <= known_2) ”
  &&  “ (hs = (haystack + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (0 <= tmp) ”
  &&  “ (tmp <= m1) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (hs <= search_end)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : (hp_cstring bytes hayoff haylen )) (PreH14 : ((hayoff + haylen ) < length)) (PreH15 : ((needleoff + ne_len ) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH18 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1 ))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH24 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : (hp_filter_offset m1 offset )) (PreH28 : (0 <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH31 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH32 : (0 <= tmp)) (PreH33 : (tmp <= m1)),
  TT && emp 
|--
  EX (position_2: Z)  (known_2: Z) ,
  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X ) ”
  &&  “ ((haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (0 <= position_2) ”
  &&  “ ((position_2 + ne_len ) <= known_2) ”
  &&  “ ((haystack + ((position * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_6 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (0 <= hayoff)) (PreH6 : (0 <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : (hp_cstring bytes hayoff haylen )) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1 ))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH23 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : (hp_filter_offset m1 offset )) (PreH27 : (0 <= position)) (PreH28 : ((position + ne_len ) <= known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH30 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH31 : (0 <= tmp)) (PreH32 : (tmp <= m1)),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  EX (table_2: (@list Z))  (position_2: Z)  (known_2: Z) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 - m1 ))) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table_2 shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (m1 <= position_2) ”
  &&  “ (position_2 < known_2) ”
  &&  “ ((hs + (m1 * sizeof(UCHAR))) = (haystack + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 - m1 ) ) ”
  &&  “ (0 <= tmp) ”
  &&  “ (tmp <= m1) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (0 <= hayoff)) (PreH6 : (0 <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : (hp_cstring bytes hayoff haylen )) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1 ))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH23 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : (hp_filter_offset m1 offset )) (PreH27 : (0 <= position)) (PreH28 : ((position + ne_len ) <= known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH30 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH31 : (0 <= tmp)) (PreH32 : (tmp <= m1)),
  TT && emp 
|--
  EX (position_2: Z)  (known_2: Z) ,
  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 - (ne_len - 1 ) ))) X ) ”
  &&  “ ((haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ ((ne_len - 1 ) <= position_2) ”
  &&  “ (position_2 < known_2) ”
  &&  “ (((haystack + ((position * sizeof(UCHAR) ) * 1)) + ((ne_len - 1 ) * sizeof(UCHAR))) = ((base + (hayoff * sizeof(UCHAR) ) ) + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 - (ne_len - 1 ) ) ) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_7 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (m1: Z) (ne: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (hs <= search_end)) (PreH2 : (tmp = 0)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (0 <= hayoff)) (PreH8 : (0 <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : (hp_cstring bytes hayoff haylen )) (PreH15 : ((hayoff + haylen ) < length)) (PreH16 : ((needleoff + ne_len ) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH19 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X )) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1 ))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH25 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : (hp_filter_offset m1 offset )) (PreH29 : (m1 <= position)) (PreH30 : (position < known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH32 : (0 <= tmp)) (PreH33 : (tmp <= m1)) (PreH34 : (tmp = (Znth (hp_hash_at (bytes) ((hayoff + position ))) table 0))) (PreH35 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) )),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  EX (table_2: (@list Z))  (position_2: Z)  (known_2: Z) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 - m1 ))) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table_2 shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (m1 <= position_2) ”
  &&  “ (position_2 < known_2) ”
  &&  “ ((hs + (m1 * sizeof(UCHAR))) = (haystack + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 - m1 ) ) ”
  &&  “ (0 <= tmp) ”
  &&  “ (tmp <= m1) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (m1: Z) (ne: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (hs <= search_end)) (PreH2 : (tmp = 0)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (0 <= hayoff)) (PreH8 : (0 <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : (hp_cstring bytes hayoff haylen )) (PreH15 : ((hayoff + haylen ) < length)) (PreH16 : ((needleoff + ne_len ) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH19 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X )) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1 ))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH25 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : (hp_filter_offset m1 offset )) (PreH29 : (m1 <= position)) (PreH30 : (position < known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH32 : (0 <= tmp)) (PreH33 : (tmp <= m1)) (PreH34 : (tmp = (Znth (hp_hash_at (bytes) ((hayoff + position ))) table 0))) (PreH35 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) )),
  TT && emp 
|--
  EX (position_2: Z)  (known_2: Z) ,
  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 - (ne_len - 1 ) ))) X ) ”
  &&  “ ((haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ ((ne_len - 1 ) <= position_2) ”
  &&  “ (position_2 < known_2) ”
  &&  “ (((haystack + ((position * sizeof(UCHAR) ) * 1)) + ((ne_len - 1 ) * sizeof(UCHAR))) = ((base + (hayoff * sizeof(UCHAR) ) ) + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 - (ne_len - 1 ) ) ) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_8 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (m1: Z) (ne: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (retval = (hp_hash_at (bytes) ((hs + ((-base) * sizeof(UCHAR))))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (0 <= hayoff)) (PreH9 : (0 <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : (hp_filter_offset m1 offset )) (PreH30 : (m1 <= position)) (PreH31 : (position < known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH33 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) )) (PreH34 : (0 <= tmp)) (PreH35 : (tmp <= m1)),
  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  (UCharArray.full base length bytes )
|--
  EX (table_2: (@list Z))  (position_2: Z)  (known_2: Z) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 - m1 ))) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table_2 shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (m1 <= position_2) ”
  &&  “ (position_2 < known_2) ”
  &&  “ (hs = (haystack + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (0 <= (Znth retval table 0)) ”
  &&  “ ((Znth retval table 0) <= m1) ”
  &&  “ ((Znth retval table 0) = (Znth (hp_hash_at (bytes) ((hayoff + position_2 ))) table_2 0)) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 - m1 ) ) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (m1: Z) (ne: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (retval = (hp_hash_at (bytes) ((hs + ((-base) * sizeof(UCHAR))))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (0 <= hayoff)) (PreH9 : (0 <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : (hp_filter_offset m1 offset )) (PreH30 : (m1 <= position)) (PreH31 : (position < known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH33 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) )) (PreH34 : (0 <= tmp)) (PreH35 : (tmp <= m1)),
  TT && emp 
|--
  EX (position_2: Z)  (known_2: Z) ,
  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 - (ne_len - 1 ) ))) X ) ”
  &&  “ ((haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ ((ne_len - 1 ) <= position_2) ”
  &&  “ (position_2 < known_2) ”
  &&  “ ((haystack + ((position * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (0 <= (Znth (hp_hash_at (bytes) (((haystack + ((position * sizeof(UCHAR) ) * 1)) + ((-base) * sizeof(UCHAR))))) table 0)) ”
  &&  “ ((Znth (hp_hash_at (bytes) (((haystack + ((position * sizeof(UCHAR) ) * 1)) + ((-base) * sizeof(UCHAR))))) table 0) <= (ne_len - 1 )) ”
  &&  “ ((Znth (hp_hash_at (bytes) (((haystack + ((position * sizeof(UCHAR) ) * 1)) + ((-base) * sizeof(UCHAR))))) table 0) = (Znth (hp_hash_at (bytes) ((hayoff + position_2 ))) table 0)) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 - (ne_len - 1 ) ) ) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_9_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (m1: Z) (ne: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <> 0)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : (hp_cstring bytes hayoff haylen )) (PreH14 : ((hayoff + haylen ) < length)) (PreH15 : ((needleoff + ne_len ) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH18 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X )) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1 ))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH24 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : (hp_filter_offset m1 offset )) (PreH28 : (m1 <= position)) (PreH29 : (position < known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH31 : (0 <= tmp)) (PreH32 : (tmp <= m1)) (PreH33 : (tmp = (Znth (hp_hash_at (bytes) ((hayoff + position ))) table 0))) (PreH34 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) )),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  EX (table_2: (@list Z))  (position_2: Z)  (known_2: Z) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table_2 shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ ((hs + ((-tmp) * sizeof(UCHAR))) = (haystack + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (0 <= tmp) ”
  &&  “ (tmp <= m1) ”
  &&  “ ((tmp = m1) -> (((position_2 + ne_len ) <= known_2) /\ ((hp_hash_at (bytes) (((hayoff + position_2 ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 )))))) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (m1: Z) (ne: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <> 0)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : (hp_cstring bytes hayoff haylen )) (PreH14 : ((hayoff + haylen ) < length)) (PreH15 : ((needleoff + ne_len ) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH18 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X )) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1 ))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH24 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : (hp_filter_offset m1 offset )) (PreH28 : (m1 <= position)) (PreH29 : (position < known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH31 : (0 <= tmp)) (PreH32 : (tmp <= m1)) (PreH33 : (tmp = (Znth (hp_hash_at (bytes) ((hayoff + position ))) table 0))) (PreH34 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) )),
  TT && emp 
|--
  EX (position_2: Z)  (known_2: Z) ,
  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X ) ”
  &&  “ ((haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ (((haystack + ((position * sizeof(UCHAR) ) * 1)) + ((-(Znth (hp_hash_at (bytes) ((hayoff + position ))) table 0)) * sizeof(UCHAR))) = ((base + (hayoff * sizeof(UCHAR) ) ) + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (((Znth (hp_hash_at (bytes) ((hayoff + position ))) table 0) = (ne_len - 1 )) -> (((position_2 + ne_len ) <= known_2) /\ ((hp_hash_at (bytes) (((hayoff + position_2 ) + (ne_len - 1 ) ))) = (hp_hash_at (bytes) ((needleoff + (ne_len - 1 ) )))))) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_9_2 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (m1: Z) (ne: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (hs > search_end)) (PreH2 : (tmp = 0)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (0 <= hayoff)) (PreH8 : (0 <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : (hp_cstring bytes hayoff haylen )) (PreH15 : ((hayoff + haylen ) < length)) (PreH16 : ((needleoff + ne_len ) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH19 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X )) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1 ))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH25 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : (hp_filter_offset m1 offset )) (PreH29 : (m1 <= position)) (PreH30 : (position < known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH32 : (0 <= tmp)) (PreH33 : (tmp <= m1)) (PreH34 : (tmp = (Znth (hp_hash_at (bytes) ((hayoff + position ))) table 0))) (PreH35 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) )),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  EX (table_2: (@list Z))  (position_2: Z)  (known_2: Z) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table_2 shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ ((hs + ((-tmp) * sizeof(UCHAR))) = (haystack + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (0 <= tmp) ”
  &&  “ (tmp <= m1) ”
  &&  “ ((tmp = m1) -> (((position_2 + ne_len ) <= known_2) /\ ((hp_hash_at (bytes) (((hayoff + position_2 ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 )))))) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (m1: Z) (ne: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (hs > search_end)) (PreH2 : (tmp = 0)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (0 <= hayoff)) (PreH8 : (0 <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : (hp_cstring bytes hayoff haylen )) (PreH15 : ((hayoff + haylen ) < length)) (PreH16 : ((needleoff + ne_len ) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH19 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X )) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1 ))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH25 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : (hp_filter_offset m1 offset )) (PreH29 : (m1 <= position)) (PreH30 : (position < known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH32 : (0 <= tmp)) (PreH33 : (tmp <= m1)) (PreH34 : (tmp = (Znth (hp_hash_at (bytes) ((hayoff + position ))) table 0))) (PreH35 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) )),
  TT && emp 
|--
  EX (position_2: Z)  (known_2: Z) ,
  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X ) ”
  &&  “ ((haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ (((haystack + ((position * sizeof(UCHAR) ) * 1)) + ((-0) * sizeof(UCHAR))) = ((base + (hayoff * sizeof(UCHAR) ) ) + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ ((0 = (ne_len - 1 )) -> (((position_2 + ne_len ) <= known_2) /\ ((hp_hash_at (bytes) (((hayoff + position_2 ) + (ne_len - 1 ) ))) = (hp_hash_at (bytes) ((needleoff + (ne_len - 1 ) )))))) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_10_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (offset >= 8)) (PreH2 : (retval <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (m1 < 15)) (PreH7 : (tmp >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (0 <= hayoff)) (PreH13 : (0 <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= known)) (PreH18 : (known <= haylen)) (PreH19 : (hp_cstring bytes hayoff haylen )) (PreH20 : ((hayoff + haylen ) < length)) (PreH21 : ((needleoff + ne_len ) <= length)) (PreH22 : (length <= INT_MAX)) (PreH23 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH24 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH25 : (ne = needle)) (PreH26 : (m1 = (ne_len - 1 ))) (PreH27 : (2 <= m1)) (PreH28 : (m1 <= 255)) (PreH29 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH30 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH31 : (1 <= shift1)) (PreH32 : (shift1 <= m1)) (PreH33 : (hp_filter_offset m1 offset )) (PreH34 : (0 <= position)) (PreH35 : (position <= known)) (PreH36 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH37 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH38 : (0 <= tmp)) (PreH39 : (tmp <= m1)) (PreH40 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  EX (table_2: (@list Z))  (position_2: Z)  (known_2: Z) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1 ))) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table_2 shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 (offset - 8 ) ) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ (hs = (haystack + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 + shift1 ) ) ”
  &&  “ (tmp = m1) ”
  &&  “ ((position_2 + ne_len ) <= known_2) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (offset >= 8)) (PreH2 : (retval <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (m1 < 15)) (PreH7 : (tmp >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (0 <= hayoff)) (PreH13 : (0 <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= known)) (PreH18 : (known <= haylen)) (PreH19 : (hp_cstring bytes hayoff haylen )) (PreH20 : ((hayoff + haylen ) < length)) (PreH21 : ((needleoff + ne_len ) <= length)) (PreH22 : (length <= INT_MAX)) (PreH23 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH24 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH25 : (ne = needle)) (PreH26 : (m1 = (ne_len - 1 ))) (PreH27 : (2 <= m1)) (PreH28 : (m1 <= 255)) (PreH29 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH30 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH31 : (1 <= shift1)) (PreH32 : (shift1 <= m1)) (PreH33 : (hp_filter_offset m1 offset )) (PreH34 : (0 <= position)) (PreH35 : (position <= known)) (PreH36 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH37 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH38 : (0 <= tmp)) (PreH39 : (tmp <= m1)) (PreH40 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  TT && emp 
|--
  EX (position_2: Z)  (known_2: Z) ,
  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1 ))) X ) ”
  &&  “ ((haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_filter_offset (ne_len - 1 ) (offset - 8 ) ) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ ((haystack + ((position * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 + shift1 ) ) ”
  &&  “ (tmp = (ne_len - 1 )) ”
  &&  “ ((position_2 + ne_len ) <= known_2) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_10_2 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (offset < 8)) (PreH2 : (retval <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (m1 < 15)) (PreH7 : (tmp >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (0 <= hayoff)) (PreH13 : (0 <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= known)) (PreH18 : (known <= haylen)) (PreH19 : (hp_cstring bytes hayoff haylen )) (PreH20 : ((hayoff + haylen ) < length)) (PreH21 : ((needleoff + ne_len ) <= length)) (PreH22 : (length <= INT_MAX)) (PreH23 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH24 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH25 : (ne = needle)) (PreH26 : (m1 = (ne_len - 1 ))) (PreH27 : (2 <= m1)) (PreH28 : (m1 <= 255)) (PreH29 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH30 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH31 : (1 <= shift1)) (PreH32 : (shift1 <= m1)) (PreH33 : (hp_filter_offset m1 offset )) (PreH34 : (0 <= position)) (PreH35 : (position <= known)) (PreH36 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH37 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH38 : (0 <= tmp)) (PreH39 : (tmp <= m1)) (PreH40 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  EX (table_2: (@list Z))  (position_2: Z)  (known_2: Z) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1 ))) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table_2 shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 (unsigned_last_nbits ((m1 - 8 )) (64)) ) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ (hs = (haystack + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 + shift1 ) ) ”
  &&  “ (tmp = m1) ”
  &&  “ ((position_2 + ne_len ) <= known_2) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (offset < 8)) (PreH2 : (retval <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (m1 < 15)) (PreH7 : (tmp >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (0 <= hayoff)) (PreH13 : (0 <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= known)) (PreH18 : (known <= haylen)) (PreH19 : (hp_cstring bytes hayoff haylen )) (PreH20 : ((hayoff + haylen ) < length)) (PreH21 : ((needleoff + ne_len ) <= length)) (PreH22 : (length <= INT_MAX)) (PreH23 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH24 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH25 : (ne = needle)) (PreH26 : (m1 = (ne_len - 1 ))) (PreH27 : (2 <= m1)) (PreH28 : (m1 <= 255)) (PreH29 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH30 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH31 : (1 <= shift1)) (PreH32 : (shift1 <= m1)) (PreH33 : (hp_filter_offset m1 offset )) (PreH34 : (0 <= position)) (PreH35 : (position <= known)) (PreH36 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH37 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH38 : (0 <= tmp)) (PreH39 : (tmp <= m1)) (PreH40 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  TT && emp 
|--
  EX (position_2: Z)  (known_2: Z) ,
  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1 ))) X ) ”
  &&  “ ((haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_filter_offset (ne_len - 1 ) (unsigned_last_nbits (((ne_len - 1 ) - 8 )) (64)) ) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ ((haystack + ((position * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 + shift1 ) ) ”
  &&  “ (tmp = (ne_len - 1 )) ”
  &&  “ ((position_2 + ne_len ) <= known_2) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_10_3 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z) (retval_2: Z)  (PreH1 : (offset >= 8)) (PreH2 : (retval_2 <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : (retval = 0)) (PreH7 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH8 : (INT_MIN <= retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (m1 >= 15)) (PreH11 : (tmp >= m1)) (PreH12 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH13 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH14 : (0 < base)) (PreH15 : ((base + length ) <= UINT_MAX)) (PreH16 : (0 <= hayoff)) (PreH17 : (0 <= needleoff)) (PreH18 : (3 <= ne_len)) (PreH19 : (ne_len <= 256)) (PreH20 : (ne_len <= hs_len)) (PreH21 : (hs_len <= known)) (PreH22 : (known <= haylen)) (PreH23 : (hp_cstring bytes hayoff haylen )) (PreH24 : ((hayoff + haylen ) < length)) (PreH25 : ((needleoff + ne_len ) <= length)) (PreH26 : (length <= INT_MAX)) (PreH27 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH28 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH29 : (ne = needle)) (PreH30 : (m1 = (ne_len - 1 ))) (PreH31 : (2 <= m1)) (PreH32 : (m1 <= 255)) (PreH33 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH34 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH35 : (1 <= shift1)) (PreH36 : (shift1 <= m1)) (PreH37 : (hp_filter_offset m1 offset )) (PreH38 : (0 <= position)) (PreH39 : (position <= known)) (PreH40 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH41 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH42 : (0 <= tmp)) (PreH43 : (tmp <= m1)) (PreH44 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  EX (table_2: (@list Z))  (position_2: Z)  (known_2: Z) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1 ))) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table_2 shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 (offset - 8 ) ) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ (hs = (haystack + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 + shift1 ) ) ”
  &&  “ (tmp = m1) ”
  &&  “ ((position_2 + ne_len ) <= known_2) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z) (retval_2: Z)  (PreH1 : (offset >= 8)) (PreH2 : (retval_2 <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : (retval = 0)) (PreH7 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH8 : (INT_MIN <= retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (m1 >= 15)) (PreH11 : (tmp >= m1)) (PreH12 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH13 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH14 : (0 < base)) (PreH15 : ((base + length ) <= UINT_MAX)) (PreH16 : (0 <= hayoff)) (PreH17 : (0 <= needleoff)) (PreH18 : (3 <= ne_len)) (PreH19 : (ne_len <= 256)) (PreH20 : (ne_len <= hs_len)) (PreH21 : (hs_len <= known)) (PreH22 : (known <= haylen)) (PreH23 : (hp_cstring bytes hayoff haylen )) (PreH24 : ((hayoff + haylen ) < length)) (PreH25 : ((needleoff + ne_len ) <= length)) (PreH26 : (length <= INT_MAX)) (PreH27 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH28 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH29 : (ne = needle)) (PreH30 : (m1 = (ne_len - 1 ))) (PreH31 : (2 <= m1)) (PreH32 : (m1 <= 255)) (PreH33 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH34 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH35 : (1 <= shift1)) (PreH36 : (shift1 <= m1)) (PreH37 : (hp_filter_offset m1 offset )) (PreH38 : (0 <= position)) (PreH39 : (position <= known)) (PreH40 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH41 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH42 : (0 <= tmp)) (PreH43 : (tmp <= m1)) (PreH44 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  TT && emp 
|--
  EX (position_2: Z)  (known_2: Z) ,
  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1 ))) X ) ”
  &&  “ ((haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_filter_offset (ne_len - 1 ) (offset - 8 ) ) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ ((haystack + ((position * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 + shift1 ) ) ”
  &&  “ (tmp = (ne_len - 1 )) ”
  &&  “ ((position_2 + ne_len ) <= known_2) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_10_4 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z) (retval_2: Z)  (PreH1 : (offset < 8)) (PreH2 : (retval_2 <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : (retval = 0)) (PreH7 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH8 : (INT_MIN <= retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (m1 >= 15)) (PreH11 : (tmp >= m1)) (PreH12 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH13 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH14 : (0 < base)) (PreH15 : ((base + length ) <= UINT_MAX)) (PreH16 : (0 <= hayoff)) (PreH17 : (0 <= needleoff)) (PreH18 : (3 <= ne_len)) (PreH19 : (ne_len <= 256)) (PreH20 : (ne_len <= hs_len)) (PreH21 : (hs_len <= known)) (PreH22 : (known <= haylen)) (PreH23 : (hp_cstring bytes hayoff haylen )) (PreH24 : ((hayoff + haylen ) < length)) (PreH25 : ((needleoff + ne_len ) <= length)) (PreH26 : (length <= INT_MAX)) (PreH27 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH28 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH29 : (ne = needle)) (PreH30 : (m1 = (ne_len - 1 ))) (PreH31 : (2 <= m1)) (PreH32 : (m1 <= 255)) (PreH33 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH34 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH35 : (1 <= shift1)) (PreH36 : (shift1 <= m1)) (PreH37 : (hp_filter_offset m1 offset )) (PreH38 : (0 <= position)) (PreH39 : (position <= known)) (PreH40 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH41 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH42 : (0 <= tmp)) (PreH43 : (tmp <= m1)) (PreH44 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  EX (table_2: (@list Z))  (position_2: Z)  (known_2: Z) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1 ))) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table_2 shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 (m1 - 8 ) ) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ (hs = (haystack + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 + shift1 ) ) ”
  &&  “ (tmp = m1) ”
  &&  “ ((position_2 + ne_len ) <= known_2) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z) (retval_2: Z)  (PreH1 : (offset < 8)) (PreH2 : (retval_2 <> 0)) (PreH3 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : (retval = 0)) (PreH7 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH8 : (INT_MIN <= retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (m1 >= 15)) (PreH11 : (tmp >= m1)) (PreH12 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH13 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH14 : (0 < base)) (PreH15 : ((base + length ) <= UINT_MAX)) (PreH16 : (0 <= hayoff)) (PreH17 : (0 <= needleoff)) (PreH18 : (3 <= ne_len)) (PreH19 : (ne_len <= 256)) (PreH20 : (ne_len <= hs_len)) (PreH21 : (hs_len <= known)) (PreH22 : (known <= haylen)) (PreH23 : (hp_cstring bytes hayoff haylen )) (PreH24 : ((hayoff + haylen ) < length)) (PreH25 : ((needleoff + ne_len ) <= length)) (PreH26 : (length <= INT_MAX)) (PreH27 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH28 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH29 : (ne = needle)) (PreH30 : (m1 = (ne_len - 1 ))) (PreH31 : (2 <= m1)) (PreH32 : (m1 <= 255)) (PreH33 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH34 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH35 : (1 <= shift1)) (PreH36 : (shift1 <= m1)) (PreH37 : (hp_filter_offset m1 offset )) (PreH38 : (0 <= position)) (PreH39 : (position <= known)) (PreH40 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH41 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH42 : (0 <= tmp)) (PreH43 : (tmp <= m1)) (PreH44 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  TT && emp 
|--
  EX (position_2: Z)  (known_2: Z) ,
  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1 ))) X ) ”
  &&  “ ((haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_filter_offset (ne_len - 1 ) ((ne_len - 1 ) - 8 ) ) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ ((haystack + ((position * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 + shift1 ) ) ”
  &&  “ (tmp = (ne_len - 1 )) ”
  &&  “ ((position_2 + ne_len ) <= known_2) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_10_5 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 >= 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (0 <= hayoff)) (PreH12 : (0 <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : (hp_cstring bytes hayoff haylen )) (PreH19 : ((hayoff + haylen ) < length)) (PreH20 : ((needleoff + ne_len ) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH23 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1 ))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH29 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : (hp_filter_offset m1 offset )) (PreH33 : (0 <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH36 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH37 : (0 <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  EX (table_2: (@list Z))  (position_2: Z)  (known_2: Z) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1 ))) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table_2 shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ (hs = (haystack + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 + shift1 ) ) ”
  &&  “ (tmp = m1) ”
  &&  “ ((position_2 + ne_len ) <= known_2) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 >= 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (0 <= hayoff)) (PreH12 : (0 <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : (hp_cstring bytes hayoff haylen )) (PreH19 : ((hayoff + haylen ) < length)) (PreH20 : ((needleoff + ne_len ) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH23 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1 ))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH29 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : (hp_filter_offset m1 offset )) (PreH33 : (0 <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH36 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH37 : (0 <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  TT && emp 
|--
  EX (position_2: Z)  (known_2: Z) ,
  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position_2 + shift1 ))) X ) ”
  &&  “ ((haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ ((haystack + ((position * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position_2 + shift1 ) ) ”
  &&  “ (tmp = (ne_len - 1 )) ”
  &&  “ ((position_2 + ne_len ) <= known_2) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_11_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (shift1: Z) (ne: Z) (m1: Z) (search_end: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (0 <= hayoff)) (PreH6 : (0 <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : (hp_cstring bytes hayoff haylen )) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position + shift1 ))) X )) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1 ))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH23 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : (hp_filter_offset m1 offset )) (PreH27 : (0 <= position)) (PreH28 : (position <= known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH30 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH31 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position + shift1 ) )) (PreH32 : (tmp = m1)) (PreH33 : ((position + ne_len ) <= known)),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  EX (table_2: (@list Z))  (position_2: Z)  (known_2: Z) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table_2 shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ ((hs + (shift1 * sizeof(UCHAR))) = (haystack + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (0 <= tmp) ”
  &&  “ (tmp <= m1) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (shift1: Z) (ne: Z) (m1: Z) (search_end: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (0 <= hayoff)) (PreH6 : (0 <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : (hp_cstring bytes hayoff haylen )) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position + shift1 ))) X )) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1 ))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH23 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : (hp_filter_offset m1 offset )) (PreH27 : (0 <= position)) (PreH28 : (position <= known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH30 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH31 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position + shift1 ) )) (PreH32 : (tmp = m1)) (PreH33 : ((position + ne_len ) <= known)),
  TT && emp 
|--
  EX (position_2: Z)  (known_2: Z) ,
  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X ) ”
  &&  “ ((haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)) = ((base + (hayoff * sizeof(UCHAR) ) ) + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ (((haystack + ((position * sizeof(UCHAR) ) * 1)) + (shift1 * sizeof(UCHAR))) = ((base + (hayoff * sizeof(UCHAR) ) ) + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (0 <= m1) ”
  &&  “ (m1 <= (ne_len - 1 )) ”
  &&  emp
).

Definition horspool_memmem_refinement_entail_wit_11_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp < m1)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : (hp_cstring bytes hayoff haylen )) (PreH14 : ((hayoff + haylen ) < length)) (PreH15 : ((needleoff + ne_len ) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH18 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1 ))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH24 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : (hp_filter_offset m1 offset )) (PreH28 : (0 <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH31 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH32 : (0 <= tmp)) (PreH33 : (tmp <= m1)) (PreH34 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  EX (table_2: (@list Z))  (position_2: Z)  (known_2: Z) ,
  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known_2) ”
  &&  “ (known_2 <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position_2)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known_2 - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table_2 shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= known_2) ”
  &&  “ (hs = (haystack + ((position_2 * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position_2 ) ”
  &&  “ (0 <= tmp) ”
  &&  “ (tmp <= m1) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table_2 )
.

Definition horspool_memmem_refinement_return_wit_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 < 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (0 <= hayoff)) (PreH12 : (0 <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : (hp_cstring bytes hayoff haylen )) (PreH19 : ((hayoff + haylen ) < length)) (PreH20 : ((needleoff + ne_len ) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH23 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1 ))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH29 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : (hp_filter_offset m1 offset )) (PreH33 : (0 <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH36 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH37 : (0 <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((hp_ptr_result ((base + hayoff )) (hs)))) X ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 < 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (0 <= hayoff)) (PreH12 : (0 <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : (hp_cstring bytes hayoff haylen )) (PreH19 : ((hayoff + haylen ) < length)) (PreH20 : ((needleoff + ne_len ) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH23 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1 ))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH29 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : (hp_filter_offset m1 offset )) (PreH33 : (0 <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH36 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH37 : (0 <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((hp_ptr_result ((base + hayoff )) (hs)))) X ) ”
  &&  emp
).

Definition horspool_memmem_refinement_return_wit_1_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 < 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (0 <= hayoff)) (PreH12 : (0 <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : (hp_cstring bytes hayoff haylen )) (PreH19 : ((hayoff + haylen ) < length)) (PreH20 : ((needleoff + ne_len ) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH23 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1 ))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH29 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : (hp_filter_offset m1 offset )) (PreH33 : (0 <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH36 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH37 : (0 <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((hp_ptr_result ((base + hayoff )) (hs)))) X )
.

Definition horspool_memmem_refinement_return_wit_2 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2 )) (PreH3 : (INT_MIN <= retval_2)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : (retval = 0)) (PreH6 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH7 : (INT_MIN <= retval)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (m1 >= 15)) (PreH10 : (tmp >= m1)) (PreH11 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH12 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (0 <= hayoff)) (PreH16 : (0 <= needleoff)) (PreH17 : (3 <= ne_len)) (PreH18 : (ne_len <= 256)) (PreH19 : (ne_len <= hs_len)) (PreH20 : (hs_len <= known)) (PreH21 : (known <= haylen)) (PreH22 : (hp_cstring bytes hayoff haylen )) (PreH23 : ((hayoff + haylen ) < length)) (PreH24 : ((needleoff + ne_len ) <= length)) (PreH25 : (length <= INT_MAX)) (PreH26 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH27 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH28 : (ne = needle)) (PreH29 : (m1 = (ne_len - 1 ))) (PreH30 : (2 <= m1)) (PreH31 : (m1 <= 255)) (PreH32 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH33 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH34 : (1 <= shift1)) (PreH35 : (shift1 <= m1)) (PreH36 : (hp_filter_offset m1 offset )) (PreH37 : (0 <= position)) (PreH38 : (position <= known)) (PreH39 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH40 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH41 : (0 <= tmp)) (PreH42 : (tmp <= m1)) (PreH43 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((hp_ptr_result ((base + hayoff )) (hs)))) X ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2 )) (PreH3 : (INT_MIN <= retval_2)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : (retval = 0)) (PreH6 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH7 : (INT_MIN <= retval)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (m1 >= 15)) (PreH10 : (tmp >= m1)) (PreH11 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH12 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (0 <= hayoff)) (PreH16 : (0 <= needleoff)) (PreH17 : (3 <= ne_len)) (PreH18 : (ne_len <= 256)) (PreH19 : (ne_len <= hs_len)) (PreH20 : (hs_len <= known)) (PreH21 : (known <= haylen)) (PreH22 : (hp_cstring bytes hayoff haylen )) (PreH23 : ((hayoff + haylen ) < length)) (PreH24 : ((needleoff + ne_len ) <= length)) (PreH25 : (length <= INT_MAX)) (PreH26 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH27 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH28 : (ne = needle)) (PreH29 : (m1 = (ne_len - 1 ))) (PreH30 : (2 <= m1)) (PreH31 : (m1 <= 255)) (PreH32 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH33 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH34 : (1 <= shift1)) (PreH35 : (shift1 <= m1)) (PreH36 : (hp_filter_offset m1 offset )) (PreH37 : (0 <= position)) (PreH38 : (position <= known)) (PreH39 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH40 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH41 : (0 <= tmp)) (PreH42 : (tmp <= m1)) (PreH43 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((hp_ptr_result ((base + hayoff )) (hs)))) X ) ”
  &&  emp
).

Definition horspool_memmem_refinement_return_wit_2_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (hp_memcmp_result bytes (hs + ((-base) * sizeof(UCHAR))) needleoff m1 retval_2 )) (PreH3 : (INT_MIN <= retval_2)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : (retval = 0)) (PreH6 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH7 : (INT_MIN <= retval)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (m1 >= 15)) (PreH10 : (tmp >= m1)) (PreH11 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH12 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH13 : (0 < base)) (PreH14 : ((base + length ) <= UINT_MAX)) (PreH15 : (0 <= hayoff)) (PreH16 : (0 <= needleoff)) (PreH17 : (3 <= ne_len)) (PreH18 : (ne_len <= 256)) (PreH19 : (ne_len <= hs_len)) (PreH20 : (hs_len <= known)) (PreH21 : (known <= haylen)) (PreH22 : (hp_cstring bytes hayoff haylen )) (PreH23 : ((hayoff + haylen ) < length)) (PreH24 : ((needleoff + ne_len ) <= length)) (PreH25 : (length <= INT_MAX)) (PreH26 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH27 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH28 : (ne = needle)) (PreH29 : (m1 = (ne_len - 1 ))) (PreH30 : (2 <= m1)) (PreH31 : (m1 <= 255)) (PreH32 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH33 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH34 : (1 <= shift1)) (PreH35 : (shift1 <= m1)) (PreH36 : (hp_filter_offset m1 offset )) (PreH37 : (0 <= position)) (PreH38 : (position <= known)) (PreH39 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH40 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH41 : (0 <= tmp)) (PreH42 : (tmp <= m1)) (PreH43 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((hp_ptr_result ((base + hayoff )) (hs)))) X )
.

Definition horspool_memmem_refinement_return_wit_3 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (hs > (search_end + (retval * sizeof(UCHAR))))) (PreH2 : (hp_probe_result haylen (search_end + (((m1 + 1 ) + (-haystack) ) * sizeof(UCHAR))) 2048 retval )) (PreH3 : (hs > search_end)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (0 <= hayoff)) (PreH9 : (0 <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : (hp_filter_offset m1 offset )) (PreH30 : (0 <= position)) (PreH31 : (position <= known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH33 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH34 : (0 <= tmp)) (PreH35 : (tmp <= m1)),
  (UCharArray.full base length bytes )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((hp_ptr_result ((base + hayoff )) (0)))) X ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (hs > (search_end + (retval * sizeof(UCHAR))))) (PreH2 : (hp_probe_result haylen (search_end + (((m1 + 1 ) + (-haystack) ) * sizeof(UCHAR))) 2048 retval )) (PreH3 : (hs > search_end)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (0 <= hayoff)) (PreH9 : (0 <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : (hp_filter_offset m1 offset )) (PreH30 : (0 <= position)) (PreH31 : (position <= known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH33 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH34 : (0 <= tmp)) (PreH35 : (tmp <= m1)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((hp_ptr_result ((base + hayoff )) (0)))) X ) ”
  &&  emp
).

Definition horspool_memmem_refinement_return_wit_3_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (hs > (search_end + (retval * sizeof(UCHAR))))) (PreH2 : (hp_probe_result haylen (search_end + (((m1 + 1 ) + (-haystack) ) * sizeof(UCHAR))) 2048 retval )) (PreH3 : (hs > search_end)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (0 <= hayoff)) (PreH9 : (0 <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : (hp_filter_offset m1 offset )) (PreH30 : (0 <= position)) (PreH31 : (position <= known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH33 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH34 : (0 <= tmp)) (PreH35 : (tmp <= m1)),
  ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((hp_ptr_result ((base + hayoff )) (0)))) X )
.

Definition horspool_memmem_refinement_partial_solve_wit_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z)  (PreH1 : (hs_len >= ne_len)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (ne_len <= hs_len)) (PreH9 : (hs_len <= haylen)) (PreH10 : (hp_cstring bytes hayoff haylen )) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )),
  (UCharArray.undef_full ( &( "shift" ) ) 256 )
  **  (UCharArray.full base length bytes )
|--
  “ ((( &( "shift" ) ) + (0 * sizeof(UCHAR))) = ( &( "shift" ) )) ”
  &&  “ (0 = 0) ”
  &&  “ (256 = 256) ”
  &&  “ (hs_len >= ne_len) ”
  &&  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X ) ”
  &&  (UCharArray.undef_full ( &( "shift" ) ) 256 )
  **  (UCharArray.full base length bytes )
.

Definition horspool_memmem_refinement_partial_solve_wit_2_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z)  (PreH1 : (i < m1)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= haylen)) (PreH12 : (hp_cstring bytes hayoff haylen )) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1 ))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH23 : (hs = haystack)) (PreH24 : (offset = 0)) (PreH25 : (1 <= i)) (PreH26 : (i <= m1)) (PreH27 : (hp_table_prefix bytes needleoff i table )) (PreH28 : (tmp = 0)) (PreH29 : (shift1 = 0)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
|--
  “ ((needle + (i * sizeof(UCHAR))) = (base + ((needleoff + i ) * sizeof(UCHAR) ) )) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z)  (PreH1 : (shift1 <= UINT64_MAX)) (PreH2 : (tmp <= UINT64_MAX)) (PreH3 : (offset <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (shift1 >= 0)) (PreH8 : (tmp >= 0)) (PreH9 : (offset >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (i <= INT_MAX)) (PreH14 : (i >= INT_MIN)) (PreH15 : (i < m1)) (PreH16 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH17 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH18 : (0 < base)) (PreH19 : ((base + length ) <= UINT_MAX)) (PreH20 : (0 <= hayoff)) (PreH21 : (0 <= needleoff)) (PreH22 : (3 <= ne_len)) (PreH23 : (ne_len <= 256)) (PreH24 : (ne_len <= hs_len)) (PreH25 : (hs_len <= haylen)) (PreH26 : (hp_cstring bytes hayoff haylen )) (PreH27 : ((hayoff + haylen ) < length)) (PreH28 : ((needleoff + ne_len ) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH31 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1 ))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH37 : (hs = haystack)) (PreH38 : (offset = 0)) (PreH39 : (1 <= i)) (PreH40 : (i <= m1)) (PreH41 : (hp_table_prefix bytes needleoff i table )) (PreH42 : (tmp = 0)) (PreH43 : (shift1 = 0)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
|--
  “ ((needle + (i * sizeof(UCHAR))) = (base + ((needleoff + i ) * sizeof(UCHAR) ) )) ”
).

Definition horspool_memmem_refinement_partial_solve_wit_2_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z)  (PreH1 : (shift1 <= UINT64_MAX)) (PreH2 : (tmp <= UINT64_MAX)) (PreH3 : (offset <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (shift1 >= 0)) (PreH8 : (tmp >= 0)) (PreH9 : (offset >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (i <= INT_MAX)) (PreH14 : (i >= INT_MIN)) (PreH15 : (i < m1)) (PreH16 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH17 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH18 : (0 < base)) (PreH19 : ((base + length ) <= UINT_MAX)) (PreH20 : (0 <= hayoff)) (PreH21 : (0 <= needleoff)) (PreH22 : (3 <= ne_len)) (PreH23 : (ne_len <= 256)) (PreH24 : (ne_len <= hs_len)) (PreH25 : (hs_len <= haylen)) (PreH26 : (hp_cstring bytes hayoff haylen )) (PreH27 : ((hayoff + haylen ) < length)) (PreH28 : ((needleoff + ne_len ) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH31 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1 ))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH37 : (hs = haystack)) (PreH38 : (offset = 0)) (PreH39 : (1 <= i)) (PreH40 : (i <= m1)) (PreH41 : (hp_table_prefix bytes needleoff i table )) (PreH42 : (tmp = 0)) (PreH43 : (shift1 = 0)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
|--
  “ ((needle + (i * sizeof(UCHAR))) = (base + ((needleoff + i ) * sizeof(UCHAR) ) )) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_2_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z)  (PreH1 : (i < m1)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= haylen)) (PreH12 : (hp_cstring bytes hayoff haylen )) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1 ))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH23 : (hs = haystack)) (PreH24 : (offset = 0)) (PreH25 : (1 <= i)) (PreH26 : (i <= m1)) (PreH27 : (hp_table_prefix bytes needleoff i table )) (PreH28 : (tmp = 0)) (PreH29 : (shift1 = 0)),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  “ ((ne + (i * sizeof(UCHAR))) = (base + ((needleoff + i ) * sizeof(UCHAR) ) )) ”
  &&  “ (1 <= (needleoff + i )) ”
  &&  “ ((needleoff + i ) < length) ”
  &&  “ (i < m1) ”
  &&  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hs = haystack) ”
  &&  “ (offset = 0) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m1) ”
  &&  “ (hp_table_prefix bytes needleoff i table ) ”
  &&  “ (tmp = 0) ”
  &&  “ (shift1 = 0) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
.

Definition horspool_memmem_refinement_partial_solve_wit_2 := horspool_memmem_refinement_partial_solve_wit_2_pure -> horspool_memmem_refinement_partial_solve_wit_2_aux.

Definition horspool_memmem_refinement_partial_solve_wit_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z) (retval: Z)  (PreH1 : (retval = (hp_hash_at (bytes) ((needleoff + i ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i < m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (0 <= hayoff)) (PreH10 : (0 <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hs = haystack)) (PreH27 : (offset = 0)) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : (hp_table_prefix bytes needleoff i table )) (PreH31 : (tmp = 0)) (PreH32 : (shift1 = 0)),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  “ (retval = (hp_hash_at (bytes) ((needleoff + i )))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (i < m1) ”
  &&  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hs = haystack) ”
  &&  “ (offset = 0) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m1) ”
  &&  “ (hp_table_prefix bytes needleoff i table ) ”
  &&  “ (tmp = 0) ”
  &&  “ (shift1 = 0) ”
  &&  (((( &( "shift" ) ) + (retval * sizeof(UCHAR)))) # UChar  |->_)
  **  (UCharArray.missing_i ( &( "shift" ) ) retval 0 256 table )
  **  (UCharArray.full base length bytes )
.

Definition horspool_memmem_refinement_partial_solve_wit_4_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z)  (PreH1 : (i >= m1)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= haylen)) (PreH12 : (hp_cstring bytes hayoff haylen )) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1 ))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH23 : (hs = haystack)) (PreH24 : (offset = 0)) (PreH25 : (1 <= i)) (PreH26 : (i <= m1)) (PreH27 : (hp_table_prefix bytes needleoff i table )) (PreH28 : (tmp = 0)) (PreH29 : (shift1 = 0)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
|--
  “ ((needle + ((ne_len - 1 ) * sizeof(UCHAR))) = (base + ((needleoff + (ne_len - 1 ) ) * sizeof(UCHAR) ) )) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z)  (PreH1 : (shift1 <= UINT64_MAX)) (PreH2 : (tmp <= UINT64_MAX)) (PreH3 : (offset <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (shift1 >= 0)) (PreH8 : (tmp >= 0)) (PreH9 : (offset >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (i >= m1)) (PreH14 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH15 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH16 : (0 < base)) (PreH17 : ((base + length ) <= UINT_MAX)) (PreH18 : (0 <= hayoff)) (PreH19 : (0 <= needleoff)) (PreH20 : (3 <= ne_len)) (PreH21 : (ne_len <= 256)) (PreH22 : (ne_len <= hs_len)) (PreH23 : (hs_len <= haylen)) (PreH24 : (hp_cstring bytes hayoff haylen )) (PreH25 : ((hayoff + haylen ) < length)) (PreH26 : ((needleoff + ne_len ) <= length)) (PreH27 : (length <= INT_MAX)) (PreH28 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH29 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH30 : (ne = needle)) (PreH31 : (m1 = (ne_len - 1 ))) (PreH32 : (2 <= m1)) (PreH33 : (m1 <= 255)) (PreH34 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH35 : (hs = haystack)) (PreH36 : (offset = 0)) (PreH37 : (1 <= i)) (PreH38 : (i <= m1)) (PreH39 : (hp_table_prefix bytes needleoff i table )) (PreH40 : (tmp = 0)) (PreH41 : (shift1 = 0)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
|--
  “ ((needle + ((ne_len - 1 ) * sizeof(UCHAR))) = (base + ((needleoff + (ne_len - 1 ) ) * sizeof(UCHAR) ) )) ”
).

Definition horspool_memmem_refinement_partial_solve_wit_4_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z)  (PreH1 : (shift1 <= UINT64_MAX)) (PreH2 : (tmp <= UINT64_MAX)) (PreH3 : (offset <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (shift1 >= 0)) (PreH8 : (tmp >= 0)) (PreH9 : (offset >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (i >= m1)) (PreH14 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH15 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH16 : (0 < base)) (PreH17 : ((base + length ) <= UINT_MAX)) (PreH18 : (0 <= hayoff)) (PreH19 : (0 <= needleoff)) (PreH20 : (3 <= ne_len)) (PreH21 : (ne_len <= 256)) (PreH22 : (ne_len <= hs_len)) (PreH23 : (hs_len <= haylen)) (PreH24 : (hp_cstring bytes hayoff haylen )) (PreH25 : ((hayoff + haylen ) < length)) (PreH26 : ((needleoff + ne_len ) <= length)) (PreH27 : (length <= INT_MAX)) (PreH28 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH29 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH30 : (ne = needle)) (PreH31 : (m1 = (ne_len - 1 ))) (PreH32 : (2 <= m1)) (PreH33 : (m1 <= 255)) (PreH34 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH35 : (hs = haystack)) (PreH36 : (offset = 0)) (PreH37 : (1 <= i)) (PreH38 : (i <= m1)) (PreH39 : (hp_table_prefix bytes needleoff i table )) (PreH40 : (tmp = 0)) (PreH41 : (shift1 = 0)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
|--
  “ ((needle + ((ne_len - 1 ) * sizeof(UCHAR))) = (base + ((needleoff + (ne_len - 1 ) ) * sizeof(UCHAR) ) )) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_4_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z)  (PreH1 : (i >= m1)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= haylen)) (PreH12 : (hp_cstring bytes hayoff haylen )) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1 ))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH23 : (hs = haystack)) (PreH24 : (offset = 0)) (PreH25 : (1 <= i)) (PreH26 : (i <= m1)) (PreH27 : (hp_table_prefix bytes needleoff i table )) (PreH28 : (tmp = 0)) (PreH29 : (shift1 = 0)),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  “ ((ne + (m1 * sizeof(UCHAR))) = (base + ((needleoff + m1 ) * sizeof(UCHAR) ) )) ”
  &&  “ (1 <= (needleoff + m1 )) ”
  &&  “ ((needleoff + m1 ) < length) ”
  &&  “ (i >= m1) ”
  &&  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hs = haystack) ”
  &&  “ (offset = 0) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m1) ”
  &&  “ (hp_table_prefix bytes needleoff i table ) ”
  &&  “ (tmp = 0) ”
  &&  “ (shift1 = 0) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
.

Definition horspool_memmem_refinement_partial_solve_wit_4 := horspool_memmem_refinement_partial_solve_wit_4_pure -> horspool_memmem_refinement_partial_solve_wit_4_aux.

Definition horspool_memmem_refinement_partial_solve_wit_5 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z) (retval: Z)  (PreH1 : (retval = (hp_hash_at (bytes) ((needleoff + m1 ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i >= m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (0 <= hayoff)) (PreH10 : (0 <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hs = haystack)) (PreH27 : (offset = 0)) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : (hp_table_prefix bytes needleoff i table )) (PreH31 : (tmp = 0)) (PreH32 : (shift1 = 0)),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  “ (retval = (hp_hash_at (bytes) ((needleoff + m1 )))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (i >= m1) ”
  &&  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hs = haystack) ”
  &&  “ (offset = 0) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m1) ”
  &&  “ (hp_table_prefix bytes needleoff i table ) ”
  &&  “ (tmp = 0) ”
  &&  “ (shift1 = 0) ”
  &&  (((( &( "shift" ) ) + (retval * sizeof(UCHAR)))) # UChar  |-> (Znth retval table 0))
  **  (UCharArray.missing_i ( &( "shift" ) ) retval 0 256 table )
  **  (UCharArray.full base length bytes )
.

Definition horspool_memmem_refinement_partial_solve_wit_6_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z) (retval: Z)  (PreH1 : (retval = (hp_hash_at (bytes) ((needleoff + m1 ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i >= m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (0 <= hayoff)) (PreH10 : (0 <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hs = haystack)) (PreH27 : (offset = 0)) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : (hp_table_prefix bytes needleoff i table )) (PreH31 : (tmp = 0)) (PreH32 : (shift1 = 0)),
  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
  **  ((( &( "shift1" ) )) # UInt64  |-> (unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table 0)) (64)) )) (64)))
|--
  “ ((needle + ((ne_len - 1 ) * sizeof(UCHAR))) = (base + ((needleoff + (ne_len - 1 ) ) * sizeof(UCHAR) ) )) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table 0)) (64)) )) (64)) <= UINT64_MAX)) (PreH2 : (tmp <= UINT64_MAX)) (PreH3 : (offset <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : ((unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table 0)) (64)) )) (64)) >= 0)) (PreH8 : (tmp >= 0)) (PreH9 : (offset >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (retval = (hp_hash_at (bytes) ((needleoff + m1 ))))) (PreH14 : (0 <= retval)) (PreH15 : (retval < 256)) (PreH16 : (i >= m1)) (PreH17 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH18 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH19 : (0 < base)) (PreH20 : ((base + length ) <= UINT_MAX)) (PreH21 : (0 <= hayoff)) (PreH22 : (0 <= needleoff)) (PreH23 : (3 <= ne_len)) (PreH24 : (ne_len <= 256)) (PreH25 : (ne_len <= hs_len)) (PreH26 : (hs_len <= haylen)) (PreH27 : (hp_cstring bytes hayoff haylen )) (PreH28 : ((hayoff + haylen ) < length)) (PreH29 : ((needleoff + ne_len ) <= length)) (PreH30 : (length <= INT_MAX)) (PreH31 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH32 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH33 : (ne = needle)) (PreH34 : (m1 = (ne_len - 1 ))) (PreH35 : (2 <= m1)) (PreH36 : (m1 <= 255)) (PreH37 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH38 : (hs = haystack)) (PreH39 : (offset = 0)) (PreH40 : (1 <= i)) (PreH41 : (i <= m1)) (PreH42 : (hp_table_prefix bytes needleoff i table )) (PreH43 : (tmp = 0)) (PreH44 : (shift1 = 0)),
  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
  **  ((( &( "shift1" ) )) # UInt64  |-> (unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table 0)) (64)) )) (64)))
|--
  “ ((needle + ((ne_len - 1 ) * sizeof(UCHAR))) = (base + ((needleoff + (ne_len - 1 ) ) * sizeof(UCHAR) ) )) ”
).

Definition horspool_memmem_refinement_partial_solve_wit_6_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table 0)) (64)) )) (64)) <= UINT64_MAX)) (PreH2 : (tmp <= UINT64_MAX)) (PreH3 : (offset <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : ((unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table 0)) (64)) )) (64)) >= 0)) (PreH8 : (tmp >= 0)) (PreH9 : (offset >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (retval = (hp_hash_at (bytes) ((needleoff + m1 ))))) (PreH14 : (0 <= retval)) (PreH15 : (retval < 256)) (PreH16 : (i >= m1)) (PreH17 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH18 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH19 : (0 < base)) (PreH20 : ((base + length ) <= UINT_MAX)) (PreH21 : (0 <= hayoff)) (PreH22 : (0 <= needleoff)) (PreH23 : (3 <= ne_len)) (PreH24 : (ne_len <= 256)) (PreH25 : (ne_len <= hs_len)) (PreH26 : (hs_len <= haylen)) (PreH27 : (hp_cstring bytes hayoff haylen )) (PreH28 : ((hayoff + haylen ) < length)) (PreH29 : ((needleoff + ne_len ) <= length)) (PreH30 : (length <= INT_MAX)) (PreH31 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH32 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH33 : (ne = needle)) (PreH34 : (m1 = (ne_len - 1 ))) (PreH35 : (2 <= m1)) (PreH36 : (m1 <= 255)) (PreH37 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH38 : (hs = haystack)) (PreH39 : (offset = 0)) (PreH40 : (1 <= i)) (PreH41 : (i <= m1)) (PreH42 : (hp_table_prefix bytes needleoff i table )) (PreH43 : (tmp = 0)) (PreH44 : (shift1 = 0)),
  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
  **  ((( &( "shift1" ) )) # UInt64  |-> (unsigned_last_nbits ((m1 - (unsigned_last_nbits ((Znth retval table 0)) (64)) )) (64)))
|--
  “ ((needle + ((ne_len - 1 ) * sizeof(UCHAR))) = (base + ((needleoff + (ne_len - 1 ) ) * sizeof(UCHAR) ) )) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_6_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z) (retval: Z)  (PreH1 : (retval = (hp_hash_at (bytes) ((needleoff + m1 ))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (i >= m1)) (PreH5 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH6 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (0 <= hayoff)) (PreH10 : (0 <= needleoff)) (PreH11 : (3 <= ne_len)) (PreH12 : (ne_len <= 256)) (PreH13 : (ne_len <= hs_len)) (PreH14 : (hs_len <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hs = haystack)) (PreH27 : (offset = 0)) (PreH28 : (1 <= i)) (PreH29 : (i <= m1)) (PreH30 : (hp_table_prefix bytes needleoff i table )) (PreH31 : (tmp = 0)) (PreH32 : (shift1 = 0)),
  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  (UCharArray.full base length bytes )
|--
  “ ((ne + (m1 * sizeof(UCHAR))) = (base + ((needleoff + m1 ) * sizeof(UCHAR) ) )) ”
  &&  “ (1 <= (needleoff + m1 )) ”
  &&  “ ((needleoff + m1 ) < length) ”
  &&  “ (retval = (hp_hash_at (bytes) ((needleoff + m1 )))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (i >= m1) ”
  &&  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hs = haystack) ”
  &&  “ (offset = 0) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m1) ”
  &&  “ (hp_table_prefix bytes needleoff i table ) ”
  &&  “ (tmp = 0) ”
  &&  “ (shift1 = 0) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
.

Definition horspool_memmem_refinement_partial_solve_wit_6 := horspool_memmem_refinement_partial_solve_wit_6_pure -> horspool_memmem_refinement_partial_solve_wit_6_aux.

Definition horspool_memmem_refinement_partial_solve_wit_7 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (ne: Z) (m1: Z) (search_end: Z) (hs: Z) (offset: Z) (i: Z) (tmp: Z) (shift1: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (hp_hash_at (bytes) ((needleoff + m1 ))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < 256)) (PreH4 : (retval = (hp_hash_at (bytes) ((needleoff + m1 ))))) (PreH5 : (0 <= retval)) (PreH6 : (retval < 256)) (PreH7 : (i >= m1)) (PreH8 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH9 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH10 : (0 < base)) (PreH11 : ((base + length ) <= UINT_MAX)) (PreH12 : (0 <= hayoff)) (PreH13 : (0 <= needleoff)) (PreH14 : (3 <= ne_len)) (PreH15 : (ne_len <= 256)) (PreH16 : (ne_len <= hs_len)) (PreH17 : (hs_len <= haylen)) (PreH18 : (hp_cstring bytes hayoff haylen )) (PreH19 : ((hayoff + haylen ) < length)) (PreH20 : ((needleoff + ne_len ) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH23 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X )) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1 ))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH29 : (hs = haystack)) (PreH30 : (offset = 0)) (PreH31 : (1 <= i)) (PreH32 : (i <= m1)) (PreH33 : (hp_table_prefix bytes needleoff i table )) (PreH34 : (tmp = 0)) (PreH35 : (shift1 = 0)),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  “ (retval_2 = (hp_hash_at (bytes) ((needleoff + m1 )))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 256) ”
  &&  “ (retval = (hp_hash_at (bytes) ((needleoff + m1 )))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (i >= m1) ”
  &&  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((hs_len - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hs = haystack) ”
  &&  “ (offset = 0) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m1) ”
  &&  “ (hp_table_prefix bytes needleoff i table ) ”
  &&  “ (tmp = 0) ”
  &&  “ (shift1 = 0) ”
  &&  (((( &( "shift" ) ) + (retval_2 * sizeof(UCHAR)))) # UChar  |->_)
  **  (UCharArray.missing_i ( &( "shift" ) ) retval_2 0 256 table )
  **  (UCharArray.full base length bytes )
.

Definition horspool_memmem_refinement_partial_solve_wit_8_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (hs > search_end)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : (hp_cstring bytes hayoff haylen )) (PreH14 : ((hayoff + haylen ) < length)) (PreH15 : ((needleoff + ne_len ) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH18 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1 ))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH24 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : (hp_filter_offset m1 offset )) (PreH28 : (0 <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH31 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH32 : (0 <= tmp)) (PreH33 : (tmp <= m1)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ ((search_end + ((((ne_len - 1 ) + 1 ) + (-haystack) ) * sizeof(UCHAR))) <= haylen) ”
  &&  “ (0 <= (search_end + ((((ne_len - 1 ) + 1 ) + (-haystack) ) * sizeof(UCHAR)))) ”
  &&  “ ((search_end + (((ne_len - 1 ) + 1 ) * sizeof(UCHAR))) = ((base + hayoff ) + (search_end + ((((ne_len - 1 ) + 1 ) + (-haystack) ) * sizeof(UCHAR))) )) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (hs > search_end)) (PreH14 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH15 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH16 : (0 < base)) (PreH17 : ((base + length ) <= UINT_MAX)) (PreH18 : (0 <= hayoff)) (PreH19 : (0 <= needleoff)) (PreH20 : (3 <= ne_len)) (PreH21 : (ne_len <= 256)) (PreH22 : (ne_len <= hs_len)) (PreH23 : (hs_len <= known)) (PreH24 : (known <= haylen)) (PreH25 : (hp_cstring bytes hayoff haylen )) (PreH26 : ((hayoff + haylen ) < length)) (PreH27 : ((needleoff + ne_len ) <= length)) (PreH28 : (length <= INT_MAX)) (PreH29 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH30 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH31 : (ne = needle)) (PreH32 : (m1 = (ne_len - 1 ))) (PreH33 : (2 <= m1)) (PreH34 : (m1 <= 255)) (PreH35 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH36 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH37 : (1 <= shift1)) (PreH38 : (shift1 <= m1)) (PreH39 : (hp_filter_offset m1 offset )) (PreH40 : (0 <= position)) (PreH41 : (position <= known)) (PreH42 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH43 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH44 : (0 <= tmp)) (PreH45 : (tmp <= m1)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ ((search_end + (((ne_len - 1 ) + 1 ) * sizeof(UCHAR))) = ((base + hayoff ) + (search_end + ((((ne_len - 1 ) + 1 ) + (-haystack) ) * sizeof(UCHAR))) )) ”
  &&  “ (0 <= (search_end + ((((ne_len - 1 ) + 1 ) + (-haystack) ) * sizeof(UCHAR)))) ”
  &&  “ ((search_end + ((((ne_len - 1 ) + 1 ) + (-haystack) ) * sizeof(UCHAR))) <= haylen) ”
).

Definition horspool_memmem_refinement_partial_solve_wit_8_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (hs > search_end)) (PreH14 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH15 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH16 : (0 < base)) (PreH17 : ((base + length ) <= UINT_MAX)) (PreH18 : (0 <= hayoff)) (PreH19 : (0 <= needleoff)) (PreH20 : (3 <= ne_len)) (PreH21 : (ne_len <= 256)) (PreH22 : (ne_len <= hs_len)) (PreH23 : (hs_len <= known)) (PreH24 : (known <= haylen)) (PreH25 : (hp_cstring bytes hayoff haylen )) (PreH26 : ((hayoff + haylen ) < length)) (PreH27 : ((needleoff + ne_len ) <= length)) (PreH28 : (length <= INT_MAX)) (PreH29 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH30 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH31 : (ne = needle)) (PreH32 : (m1 = (ne_len - 1 ))) (PreH33 : (2 <= m1)) (PreH34 : (m1 <= 255)) (PreH35 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH36 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH37 : (1 <= shift1)) (PreH38 : (shift1 <= m1)) (PreH39 : (hp_filter_offset m1 offset )) (PreH40 : (0 <= position)) (PreH41 : (position <= known)) (PreH42 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH43 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH44 : (0 <= tmp)) (PreH45 : (tmp <= m1)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ ((search_end + (((ne_len - 1 ) + 1 ) * sizeof(UCHAR))) = ((base + hayoff ) + (search_end + ((((ne_len - 1 ) + 1 ) + (-haystack) ) * sizeof(UCHAR))) )) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_8_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (hs > search_end)) (PreH14 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH15 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH16 : (0 < base)) (PreH17 : ((base + length ) <= UINT_MAX)) (PreH18 : (0 <= hayoff)) (PreH19 : (0 <= needleoff)) (PreH20 : (3 <= ne_len)) (PreH21 : (ne_len <= 256)) (PreH22 : (ne_len <= hs_len)) (PreH23 : (hs_len <= known)) (PreH24 : (known <= haylen)) (PreH25 : (hp_cstring bytes hayoff haylen )) (PreH26 : ((hayoff + haylen ) < length)) (PreH27 : ((needleoff + ne_len ) <= length)) (PreH28 : (length <= INT_MAX)) (PreH29 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH30 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH31 : (ne = needle)) (PreH32 : (m1 = (ne_len - 1 ))) (PreH33 : (2 <= m1)) (PreH34 : (m1 <= 255)) (PreH35 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH36 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH37 : (1 <= shift1)) (PreH38 : (shift1 <= m1)) (PreH39 : (hp_filter_offset m1 offset )) (PreH40 : (0 <= position)) (PreH41 : (position <= known)) (PreH42 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH43 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH44 : (0 <= tmp)) (PreH45 : (tmp <= m1)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (0 <= (search_end + ((((ne_len - 1 ) + 1 ) + (-haystack) ) * sizeof(UCHAR)))) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_8_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (hs > search_end)) (PreH14 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH15 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH16 : (0 < base)) (PreH17 : ((base + length ) <= UINT_MAX)) (PreH18 : (0 <= hayoff)) (PreH19 : (0 <= needleoff)) (PreH20 : (3 <= ne_len)) (PreH21 : (ne_len <= 256)) (PreH22 : (ne_len <= hs_len)) (PreH23 : (hs_len <= known)) (PreH24 : (known <= haylen)) (PreH25 : (hp_cstring bytes hayoff haylen )) (PreH26 : ((hayoff + haylen ) < length)) (PreH27 : ((needleoff + ne_len ) <= length)) (PreH28 : (length <= INT_MAX)) (PreH29 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH30 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH31 : (ne = needle)) (PreH32 : (m1 = (ne_len - 1 ))) (PreH33 : (2 <= m1)) (PreH34 : (m1 <= 255)) (PreH35 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH36 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH37 : (1 <= shift1)) (PreH38 : (shift1 <= m1)) (PreH39 : (hp_filter_offset m1 offset )) (PreH40 : (0 <= position)) (PreH41 : (position <= known)) (PreH42 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH43 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH44 : (0 <= tmp)) (PreH45 : (tmp <= m1)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ ((search_end + ((((ne_len - 1 ) + 1 ) + (-haystack) ) * sizeof(UCHAR))) <= haylen) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_8_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (hs > search_end)) (PreH2 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH3 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH4 : (0 < base)) (PreH5 : ((base + length ) <= UINT_MAX)) (PreH6 : (0 <= hayoff)) (PreH7 : (0 <= needleoff)) (PreH8 : (3 <= ne_len)) (PreH9 : (ne_len <= 256)) (PreH10 : (ne_len <= hs_len)) (PreH11 : (hs_len <= known)) (PreH12 : (known <= haylen)) (PreH13 : (hp_cstring bytes hayoff haylen )) (PreH14 : ((hayoff + haylen ) < length)) (PreH15 : ((needleoff + ne_len ) <= length)) (PreH16 : (length <= INT_MAX)) (PreH17 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH18 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH19 : (ne = needle)) (PreH20 : (m1 = (ne_len - 1 ))) (PreH21 : (2 <= m1)) (PreH22 : (m1 <= 255)) (PreH23 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH24 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH25 : (1 <= shift1)) (PreH26 : (shift1 <= m1)) (PreH27 : (hp_filter_offset m1 offset )) (PreH28 : (0 <= position)) (PreH29 : (position <= known)) (PreH30 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH31 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH32 : (0 <= tmp)) (PreH33 : (tmp <= m1)),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  “ ((search_end + ((m1 + 1 ) * sizeof(UCHAR))) = ((base + hayoff ) + (search_end + (((m1 + 1 ) + (-haystack) ) * sizeof(UCHAR))) )) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= (search_end + (((m1 + 1 ) + (-haystack) ) * sizeof(UCHAR)))) ”
  &&  “ ((search_end + (((m1 + 1 ) + (-haystack) ) * sizeof(UCHAR))) <= haylen) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ (hs > search_end) ”
  &&  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known) ”
  &&  “ (known <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= known) ”
  &&  “ (hs = (haystack + ((position * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position ) ”
  &&  “ (0 <= tmp) ”
  &&  “ (tmp <= m1) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
.

Definition horspool_memmem_refinement_partial_solve_wit_8 := horspool_memmem_refinement_partial_solve_wit_8_pure -> horspool_memmem_refinement_partial_solve_wit_8_aux.

Definition horspool_memmem_refinement_partial_solve_wit_9_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (m1: Z) (ne: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (0 <= hayoff)) (PreH6 : (0 <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : (hp_cstring bytes hayoff haylen )) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X )) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1 ))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH23 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : (hp_filter_offset m1 offset )) (PreH27 : (m1 <= position)) (PreH28 : (position < known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH30 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) )) (PreH31 : (0 <= tmp)) (PreH32 : (tmp <= m1)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ ((hs + ((-base) * sizeof(UCHAR))) < length) ”
  &&  “ (1 <= (hs + ((-base) * sizeof(UCHAR)))) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (m1: Z) (ne: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH14 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH15 : (0 < base)) (PreH16 : ((base + length ) <= UINT_MAX)) (PreH17 : (0 <= hayoff)) (PreH18 : (0 <= needleoff)) (PreH19 : (3 <= ne_len)) (PreH20 : (ne_len <= 256)) (PreH21 : (ne_len <= hs_len)) (PreH22 : (hs_len <= known)) (PreH23 : (known <= haylen)) (PreH24 : (hp_cstring bytes hayoff haylen )) (PreH25 : ((hayoff + haylen ) < length)) (PreH26 : ((needleoff + ne_len ) <= length)) (PreH27 : (length <= INT_MAX)) (PreH28 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH29 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X )) (PreH30 : (ne = needle)) (PreH31 : (m1 = (ne_len - 1 ))) (PreH32 : (2 <= m1)) (PreH33 : (m1 <= 255)) (PreH34 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH35 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH36 : (1 <= shift1)) (PreH37 : (shift1 <= m1)) (PreH38 : (hp_filter_offset m1 offset )) (PreH39 : (m1 <= position)) (PreH40 : (position < known)) (PreH41 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH42 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) )) (PreH43 : (0 <= tmp)) (PreH44 : (tmp <= m1)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (1 <= (hs + ((-base) * sizeof(UCHAR)))) ”
  &&  “ ((hs + ((-base) * sizeof(UCHAR))) < length) ”
).

Definition horspool_memmem_refinement_partial_solve_wit_9_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (m1: Z) (ne: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH14 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH15 : (0 < base)) (PreH16 : ((base + length ) <= UINT_MAX)) (PreH17 : (0 <= hayoff)) (PreH18 : (0 <= needleoff)) (PreH19 : (3 <= ne_len)) (PreH20 : (ne_len <= 256)) (PreH21 : (ne_len <= hs_len)) (PreH22 : (hs_len <= known)) (PreH23 : (known <= haylen)) (PreH24 : (hp_cstring bytes hayoff haylen )) (PreH25 : ((hayoff + haylen ) < length)) (PreH26 : ((needleoff + ne_len ) <= length)) (PreH27 : (length <= INT_MAX)) (PreH28 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH29 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X )) (PreH30 : (ne = needle)) (PreH31 : (m1 = (ne_len - 1 ))) (PreH32 : (2 <= m1)) (PreH33 : (m1 <= 255)) (PreH34 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH35 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH36 : (1 <= shift1)) (PreH37 : (shift1 <= m1)) (PreH38 : (hp_filter_offset m1 offset )) (PreH39 : (m1 <= position)) (PreH40 : (position < known)) (PreH41 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH42 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) )) (PreH43 : (0 <= tmp)) (PreH44 : (tmp <= m1)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (1 <= (hs + ((-base) * sizeof(UCHAR)))) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_9_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (m1: Z) (ne: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH14 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH15 : (0 < base)) (PreH16 : ((base + length ) <= UINT_MAX)) (PreH17 : (0 <= hayoff)) (PreH18 : (0 <= needleoff)) (PreH19 : (3 <= ne_len)) (PreH20 : (ne_len <= 256)) (PreH21 : (ne_len <= hs_len)) (PreH22 : (hs_len <= known)) (PreH23 : (known <= haylen)) (PreH24 : (hp_cstring bytes hayoff haylen )) (PreH25 : ((hayoff + haylen ) < length)) (PreH26 : ((needleoff + ne_len ) <= length)) (PreH27 : (length <= INT_MAX)) (PreH28 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH29 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X )) (PreH30 : (ne = needle)) (PreH31 : (m1 = (ne_len - 1 ))) (PreH32 : (2 <= m1)) (PreH33 : (m1 <= 255)) (PreH34 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH35 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH36 : (1 <= shift1)) (PreH37 : (shift1 <= m1)) (PreH38 : (hp_filter_offset m1 offset )) (PreH39 : (m1 <= position)) (PreH40 : (position < known)) (PreH41 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH42 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) )) (PreH43 : (0 <= tmp)) (PreH44 : (tmp <= m1)),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ ((hs + ((-base) * sizeof(UCHAR))) < length) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_9_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (m1: Z) (ne: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH2 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (0 <= hayoff)) (PreH6 : (0 <= needleoff)) (PreH7 : (3 <= ne_len)) (PreH8 : (ne_len <= 256)) (PreH9 : (ne_len <= hs_len)) (PreH10 : (hs_len <= known)) (PreH11 : (known <= haylen)) (PreH12 : (hp_cstring bytes hayoff haylen )) (PreH13 : ((hayoff + haylen ) < length)) (PreH14 : ((needleoff + ne_len ) <= length)) (PreH15 : (length <= INT_MAX)) (PreH16 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH17 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X )) (PreH18 : (ne = needle)) (PreH19 : (m1 = (ne_len - 1 ))) (PreH20 : (2 <= m1)) (PreH21 : (m1 <= 255)) (PreH22 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH23 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH24 : (1 <= shift1)) (PreH25 : (shift1 <= m1)) (PreH26 : (hp_filter_offset m1 offset )) (PreH27 : (m1 <= position)) (PreH28 : (position < known)) (PreH29 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH30 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) )) (PreH31 : (0 <= tmp)) (PreH32 : (tmp <= m1)),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  “ (hs = (base + ((hs + ((-base) * sizeof(UCHAR))) * sizeof(UCHAR) ) )) ”
  &&  “ (1 <= (hs + ((-base) * sizeof(UCHAR)))) ”
  &&  “ ((hs + ((-base) * sizeof(UCHAR))) < length) ”
  &&  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known) ”
  &&  “ (known <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (m1 <= position) ”
  &&  “ (position < known) ”
  &&  “ (hs = (haystack + ((position * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) ) ”
  &&  “ (0 <= tmp) ”
  &&  “ (tmp <= m1) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
.

Definition horspool_memmem_refinement_partial_solve_wit_9 := horspool_memmem_refinement_partial_solve_wit_9_pure -> horspool_memmem_refinement_partial_solve_wit_9_aux.

Definition horspool_memmem_refinement_partial_solve_wit_10 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (m1: Z) (ne: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (retval = (hp_hash_at (bytes) ((hs + ((-base) * sizeof(UCHAR))))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < 256)) (PreH4 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH5 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH6 : (0 < base)) (PreH7 : ((base + length ) <= UINT_MAX)) (PreH8 : (0 <= hayoff)) (PreH9 : (0 <= needleoff)) (PreH10 : (3 <= ne_len)) (PreH11 : (ne_len <= 256)) (PreH12 : (ne_len <= hs_len)) (PreH13 : (hs_len <= known)) (PreH14 : (known <= haylen)) (PreH15 : (hp_cstring bytes hayoff haylen )) (PreH16 : ((hayoff + haylen ) < length)) (PreH17 : ((needleoff + ne_len ) <= length)) (PreH18 : (length <= INT_MAX)) (PreH19 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X )) (PreH21 : (ne = needle)) (PreH22 : (m1 = (ne_len - 1 ))) (PreH23 : (2 <= m1)) (PreH24 : (m1 <= 255)) (PreH25 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH26 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH27 : (1 <= shift1)) (PreH28 : (shift1 <= m1)) (PreH29 : (hp_filter_offset m1 offset )) (PreH30 : (m1 <= position)) (PreH31 : (position < known)) (PreH32 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH33 : (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) )) (PreH34 : (0 <= tmp)) (PreH35 : (tmp <= m1)),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  “ (retval = (hp_hash_at (bytes) ((hs + ((-base) * sizeof(UCHAR)))))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known) ”
  &&  “ (known <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((position - m1 ))) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (m1 <= position) ”
  &&  “ (position < known) ”
  &&  “ (hs = (haystack + ((position * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len (position - m1 ) ) ”
  &&  “ (0 <= tmp) ”
  &&  “ (tmp <= m1) ”
  &&  (((( &( "shift" ) ) + (retval * sizeof(UCHAR)))) # UChar  |-> (Znth retval table 0))
  **  (UCharArray.missing_i ( &( "shift" ) ) retval 0 256 table )
  **  (UCharArray.full base length bytes )
.

Definition horspool_memmem_refinement_partial_solve_wit_11_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (m1 >= 15)) (PreH2 : (tmp >= m1)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (0 <= hayoff)) (PreH8 : (0 <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : (hp_cstring bytes hayoff haylen )) (PreH15 : ((hayoff + haylen ) < length)) (PreH16 : ((needleoff + ne_len ) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH19 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1 ))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH25 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : (hp_filter_offset m1 offset )) (PreH29 : (0 <= position)) (PreH30 : (position <= known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH32 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH33 : (0 <= tmp)) (PreH34 : (tmp <= m1)) (PreH35 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (((needleoff + offset ) + 8 ) <= length) ”
  &&  “ (((hs + (((-base) + offset ) * sizeof(UCHAR))) + 8 ) <= length) ”
  &&  “ (0 <= (needleoff + offset )) ”
  &&  “ (0 <= (hs + (((-base) + offset ) * sizeof(UCHAR)))) ”
  &&  “ ((needle + (offset * sizeof(UCHAR))) = (base + (needleoff + offset ) )) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (m1 >= 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (0 <= hayoff)) (PreH20 : (0 <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : (hp_cstring bytes hayoff haylen )) (PreH27 : ((hayoff + haylen ) < length)) (PreH28 : ((needleoff + ne_len ) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH31 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1 ))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH37 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : (hp_filter_offset m1 offset )) (PreH41 : (0 <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH44 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH45 : (0 <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ ((needle + (offset * sizeof(UCHAR))) = (base + (needleoff + offset ) )) ”
  &&  “ (0 <= (hs + (((-base) + offset ) * sizeof(UCHAR)))) ”
  &&  “ (((hs + (((-base) + offset ) * sizeof(UCHAR))) + 8 ) <= length) ”
  &&  “ (((needleoff + offset ) + 8 ) <= length) ”
).

Definition horspool_memmem_refinement_partial_solve_wit_11_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (m1 >= 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (0 <= hayoff)) (PreH20 : (0 <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : (hp_cstring bytes hayoff haylen )) (PreH27 : ((hayoff + haylen ) < length)) (PreH28 : ((needleoff + ne_len ) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH31 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1 ))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH37 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : (hp_filter_offset m1 offset )) (PreH41 : (0 <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH44 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH45 : (0 <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ ((needle + (offset * sizeof(UCHAR))) = (base + (needleoff + offset ) )) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_11_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (m1 >= 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (0 <= hayoff)) (PreH20 : (0 <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : (hp_cstring bytes hayoff haylen )) (PreH27 : ((hayoff + haylen ) < length)) (PreH28 : ((needleoff + ne_len ) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH31 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1 ))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH37 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : (hp_filter_offset m1 offset )) (PreH41 : (0 <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH44 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH45 : (0 <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (0 <= (hs + (((-base) + offset ) * sizeof(UCHAR)))) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_11_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (m1 >= 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (0 <= hayoff)) (PreH20 : (0 <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : (hp_cstring bytes hayoff haylen )) (PreH27 : ((hayoff + haylen ) < length)) (PreH28 : ((needleoff + ne_len ) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH31 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1 ))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH37 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : (hp_filter_offset m1 offset )) (PreH41 : (0 <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH44 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH45 : (0 <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (((hs + (((-base) + offset ) * sizeof(UCHAR))) + 8 ) <= length) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_11_pure_split_goal_4 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (m1 >= 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (0 <= hayoff)) (PreH20 : (0 <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : (hp_cstring bytes hayoff haylen )) (PreH27 : ((hayoff + haylen ) < length)) (PreH28 : ((needleoff + ne_len ) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH31 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1 ))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH37 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : (hp_filter_offset m1 offset )) (PreH41 : (0 <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH44 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH45 : (0 <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (((needleoff + offset ) + 8 ) <= length) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_11_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (m1 >= 15)) (PreH2 : (tmp >= m1)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (0 <= hayoff)) (PreH8 : (0 <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : (hp_cstring bytes hayoff haylen )) (PreH15 : ((hayoff + haylen ) < length)) (PreH16 : ((needleoff + ne_len ) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH19 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1 ))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH25 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : (hp_filter_offset m1 offset )) (PreH29 : (0 <= position)) (PreH30 : (position <= known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH32 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH33 : (0 <= tmp)) (PreH34 : (tmp <= m1)) (PreH35 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  “ ((hs + (offset * sizeof(UCHAR))) = (base + (hs + (((-base) + offset ) * sizeof(UCHAR))) )) ”
  &&  “ ((ne + (offset * sizeof(UCHAR))) = (base + (needleoff + offset ) )) ”
  &&  “ (0 <= (hs + (((-base) + offset ) * sizeof(UCHAR)))) ”
  &&  “ (0 <= (needleoff + offset )) ”
  &&  “ (0 <= 8) ”
  &&  “ (((hs + (((-base) + offset ) * sizeof(UCHAR))) + 8 ) <= length) ”
  &&  “ (((needleoff + offset ) + 8 ) <= length) ”
  &&  “ (m1 >= 15) ”
  &&  “ (tmp >= m1) ”
  &&  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known) ”
  &&  “ (known <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= known) ”
  &&  “ (hs = (haystack + ((position * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position ) ”
  &&  “ (0 <= tmp) ”
  &&  “ (tmp <= m1) ”
  &&  “ ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 )))))) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
.

Definition horspool_memmem_refinement_partial_solve_wit_11 := horspool_memmem_refinement_partial_solve_wit_11_pure -> horspool_memmem_refinement_partial_solve_wit_11_aux.

Definition horspool_memmem_refinement_partial_solve_wit_12_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (m1 < 15)) (PreH2 : (tmp >= m1)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (0 <= hayoff)) (PreH8 : (0 <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : (hp_cstring bytes hayoff haylen )) (PreH15 : ((hayoff + haylen ) < length)) (PreH16 : ((needleoff + ne_len ) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH19 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1 ))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH25 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : (hp_filter_offset m1 offset )) (PreH29 : (0 <= position)) (PreH30 : (position <= known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH32 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH33 : (0 <= tmp)) (PreH34 : (tmp <= m1)) (PreH35 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (((hs + ((-base) * sizeof(UCHAR))) + (ne_len - 1 ) ) <= length) ”
  &&  “ (0 <= (hs + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (needle = (base + needleoff )) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (m1 < 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (0 <= hayoff)) (PreH20 : (0 <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : (hp_cstring bytes hayoff haylen )) (PreH27 : ((hayoff + haylen ) < length)) (PreH28 : ((needleoff + ne_len ) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH31 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1 ))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH37 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : (hp_filter_offset m1 offset )) (PreH41 : (0 <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH44 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH45 : (0 <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (needle = (base + needleoff )) ”
  &&  “ (0 <= (hs + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (((hs + ((-base) * sizeof(UCHAR))) + (ne_len - 1 ) ) <= length) ”
).

Definition horspool_memmem_refinement_partial_solve_wit_12_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (m1 < 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (0 <= hayoff)) (PreH20 : (0 <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : (hp_cstring bytes hayoff haylen )) (PreH27 : ((hayoff + haylen ) < length)) (PreH28 : ((needleoff + ne_len ) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH31 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1 ))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH37 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : (hp_filter_offset m1 offset )) (PreH41 : (0 <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH44 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH45 : (0 <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (needle = (base + needleoff )) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_12_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (m1 < 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (0 <= hayoff)) (PreH20 : (0 <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : (hp_cstring bytes hayoff haylen )) (PreH27 : ((hayoff + haylen ) < length)) (PreH28 : ((needleoff + ne_len ) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH31 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1 ))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH37 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : (hp_filter_offset m1 offset )) (PreH41 : (0 <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH44 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH45 : (0 <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (0 <= (hs + ((-base) * sizeof(UCHAR)))) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_12_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (m1 < 15)) (PreH14 : (tmp >= m1)) (PreH15 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH16 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH17 : (0 < base)) (PreH18 : ((base + length ) <= UINT_MAX)) (PreH19 : (0 <= hayoff)) (PreH20 : (0 <= needleoff)) (PreH21 : (3 <= ne_len)) (PreH22 : (ne_len <= 256)) (PreH23 : (ne_len <= hs_len)) (PreH24 : (hs_len <= known)) (PreH25 : (known <= haylen)) (PreH26 : (hp_cstring bytes hayoff haylen )) (PreH27 : ((hayoff + haylen ) < length)) (PreH28 : ((needleoff + ne_len ) <= length)) (PreH29 : (length <= INT_MAX)) (PreH30 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH31 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH32 : (ne = needle)) (PreH33 : (m1 = (ne_len - 1 ))) (PreH34 : (2 <= m1)) (PreH35 : (m1 <= 255)) (PreH36 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH37 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH38 : (1 <= shift1)) (PreH39 : (shift1 <= m1)) (PreH40 : (hp_filter_offset m1 offset )) (PreH41 : (0 <= position)) (PreH42 : (position <= known)) (PreH43 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH44 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH45 : (0 <= tmp)) (PreH46 : (tmp <= m1)) (PreH47 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (((hs + ((-base) * sizeof(UCHAR))) + (ne_len - 1 ) ) <= length) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_12_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z)  (PreH1 : (m1 < 15)) (PreH2 : (tmp >= m1)) (PreH3 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH4 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (0 <= hayoff)) (PreH8 : (0 <= needleoff)) (PreH9 : (3 <= ne_len)) (PreH10 : (ne_len <= 256)) (PreH11 : (ne_len <= hs_len)) (PreH12 : (hs_len <= known)) (PreH13 : (known <= haylen)) (PreH14 : (hp_cstring bytes hayoff haylen )) (PreH15 : ((hayoff + haylen ) < length)) (PreH16 : ((needleoff + ne_len ) <= length)) (PreH17 : (length <= INT_MAX)) (PreH18 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH19 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH20 : (ne = needle)) (PreH21 : (m1 = (ne_len - 1 ))) (PreH22 : (2 <= m1)) (PreH23 : (m1 <= 255)) (PreH24 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH25 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH26 : (1 <= shift1)) (PreH27 : (shift1 <= m1)) (PreH28 : (hp_filter_offset m1 offset )) (PreH29 : (0 <= position)) (PreH30 : (position <= known)) (PreH31 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH32 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH33 : (0 <= tmp)) (PreH34 : (tmp <= m1)) (PreH35 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  “ (hs = (base + (hs + ((-base) * sizeof(UCHAR))) )) ”
  &&  “ (ne = (base + needleoff )) ”
  &&  “ (0 <= (hs + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (0 <= m1) ”
  &&  “ (((hs + ((-base) * sizeof(UCHAR))) + m1 ) <= length) ”
  &&  “ ((needleoff + m1 ) <= length) ”
  &&  “ (m1 < 15) ”
  &&  “ (tmp >= m1) ”
  &&  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known) ”
  &&  “ (known <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= known) ”
  &&  “ (hs = (haystack + ((position * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position ) ”
  &&  “ (0 <= tmp) ”
  &&  “ (tmp <= m1) ”
  &&  “ ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 )))))) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
.

Definition horspool_memmem_refinement_partial_solve_wit_12 := horspool_memmem_refinement_partial_solve_wit_12_pure -> horspool_memmem_refinement_partial_solve_wit_12_aux.

Definition horspool_memmem_refinement_partial_solve_wit_13_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 >= 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (0 <= hayoff)) (PreH12 : (0 <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : (hp_cstring bytes hayoff haylen )) (PreH19 : ((hayoff + haylen ) < length)) (PreH20 : ((needleoff + ne_len ) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH23 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1 ))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH29 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : (hp_filter_offset m1 offset )) (PreH33 : (0 <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH36 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH37 : (0 <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (((hs + ((-base) * sizeof(UCHAR))) + (ne_len - 1 ) ) <= length) ”
  &&  “ (0 <= (hs + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (needle = (base + needleoff )) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (retval = 0)) (PreH14 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH15 : (INT_MIN <= retval)) (PreH16 : (retval <= INT_MAX)) (PreH17 : (m1 >= 15)) (PreH18 : (tmp >= m1)) (PreH19 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH20 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH21 : (0 < base)) (PreH22 : ((base + length ) <= UINT_MAX)) (PreH23 : (0 <= hayoff)) (PreH24 : (0 <= needleoff)) (PreH25 : (3 <= ne_len)) (PreH26 : (ne_len <= 256)) (PreH27 : (ne_len <= hs_len)) (PreH28 : (hs_len <= known)) (PreH29 : (known <= haylen)) (PreH30 : (hp_cstring bytes hayoff haylen )) (PreH31 : ((hayoff + haylen ) < length)) (PreH32 : ((needleoff + ne_len ) <= length)) (PreH33 : (length <= INT_MAX)) (PreH34 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH35 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH36 : (ne = needle)) (PreH37 : (m1 = (ne_len - 1 ))) (PreH38 : (2 <= m1)) (PreH39 : (m1 <= 255)) (PreH40 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH41 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH42 : (1 <= shift1)) (PreH43 : (shift1 <= m1)) (PreH44 : (hp_filter_offset m1 offset )) (PreH45 : (0 <= position)) (PreH46 : (position <= known)) (PreH47 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH48 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH49 : (0 <= tmp)) (PreH50 : (tmp <= m1)) (PreH51 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (needle = (base + needleoff )) ”
  &&  “ (0 <= (hs + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (((hs + ((-base) * sizeof(UCHAR))) + (ne_len - 1 ) ) <= length) ”
).

Definition horspool_memmem_refinement_partial_solve_wit_13_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (retval = 0)) (PreH14 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH15 : (INT_MIN <= retval)) (PreH16 : (retval <= INT_MAX)) (PreH17 : (m1 >= 15)) (PreH18 : (tmp >= m1)) (PreH19 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH20 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH21 : (0 < base)) (PreH22 : ((base + length ) <= UINT_MAX)) (PreH23 : (0 <= hayoff)) (PreH24 : (0 <= needleoff)) (PreH25 : (3 <= ne_len)) (PreH26 : (ne_len <= 256)) (PreH27 : (ne_len <= hs_len)) (PreH28 : (hs_len <= known)) (PreH29 : (known <= haylen)) (PreH30 : (hp_cstring bytes hayoff haylen )) (PreH31 : ((hayoff + haylen ) < length)) (PreH32 : ((needleoff + ne_len ) <= length)) (PreH33 : (length <= INT_MAX)) (PreH34 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH35 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH36 : (ne = needle)) (PreH37 : (m1 = (ne_len - 1 ))) (PreH38 : (2 <= m1)) (PreH39 : (m1 <= 255)) (PreH40 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH41 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH42 : (1 <= shift1)) (PreH43 : (shift1 <= m1)) (PreH44 : (hp_filter_offset m1 offset )) (PreH45 : (0 <= position)) (PreH46 : (position <= known)) (PreH47 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH48 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH49 : (0 <= tmp)) (PreH50 : (tmp <= m1)) (PreH51 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (needle = (base + needleoff )) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_13_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (retval = 0)) (PreH14 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH15 : (INT_MIN <= retval)) (PreH16 : (retval <= INT_MAX)) (PreH17 : (m1 >= 15)) (PreH18 : (tmp >= m1)) (PreH19 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH20 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH21 : (0 < base)) (PreH22 : ((base + length ) <= UINT_MAX)) (PreH23 : (0 <= hayoff)) (PreH24 : (0 <= needleoff)) (PreH25 : (3 <= ne_len)) (PreH26 : (ne_len <= 256)) (PreH27 : (ne_len <= hs_len)) (PreH28 : (hs_len <= known)) (PreH29 : (known <= haylen)) (PreH30 : (hp_cstring bytes hayoff haylen )) (PreH31 : ((hayoff + haylen ) < length)) (PreH32 : ((needleoff + ne_len ) <= length)) (PreH33 : (length <= INT_MAX)) (PreH34 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH35 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH36 : (ne = needle)) (PreH37 : (m1 = (ne_len - 1 ))) (PreH38 : (2 <= m1)) (PreH39 : (m1 <= 255)) (PreH40 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH41 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH42 : (1 <= shift1)) (PreH43 : (shift1 <= m1)) (PreH44 : (hp_filter_offset m1 offset )) (PreH45 : (0 <= position)) (PreH46 : (position <= known)) (PreH47 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH48 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH49 : (0 <= tmp)) (PreH50 : (tmp <= m1)) (PreH51 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (0 <= (hs + ((-base) * sizeof(UCHAR)))) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_13_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (tmp <= UINT64_MAX)) (PreH2 : (offset <= UINT64_MAX)) (PreH3 : (shift1 <= UINT64_MAX)) (PreH4 : (m1 <= UINT64_MAX)) (PreH5 : (ne_len <= UINT64_MAX)) (PreH6 : (hs_len <= UINT64_MAX)) (PreH7 : (tmp >= 0)) (PreH8 : (offset >= 0)) (PreH9 : (shift1 >= 0)) (PreH10 : (m1 >= 0)) (PreH11 : (ne_len >= 0)) (PreH12 : (hs_len >= 0)) (PreH13 : (retval = 0)) (PreH14 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH15 : (INT_MIN <= retval)) (PreH16 : (retval <= INT_MAX)) (PreH17 : (m1 >= 15)) (PreH18 : (tmp >= m1)) (PreH19 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH20 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH21 : (0 < base)) (PreH22 : ((base + length ) <= UINT_MAX)) (PreH23 : (0 <= hayoff)) (PreH24 : (0 <= needleoff)) (PreH25 : (3 <= ne_len)) (PreH26 : (ne_len <= 256)) (PreH27 : (ne_len <= hs_len)) (PreH28 : (hs_len <= known)) (PreH29 : (known <= haylen)) (PreH30 : (hp_cstring bytes hayoff haylen )) (PreH31 : ((hayoff + haylen ) < length)) (PreH32 : ((needleoff + ne_len ) <= length)) (PreH33 : (length <= INT_MAX)) (PreH34 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH35 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH36 : (ne = needle)) (PreH37 : (m1 = (ne_len - 1 ))) (PreH38 : (2 <= m1)) (PreH39 : (m1 <= 255)) (PreH40 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH41 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH42 : (1 <= shift1)) (PreH43 : (shift1 <= m1)) (PreH44 : (hp_filter_offset m1 offset )) (PreH45 : (0 <= position)) (PreH46 : (position <= known)) (PreH47 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH48 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH49 : (0 <= tmp)) (PreH50 : (tmp <= m1)) (PreH51 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "hs_len" ) )) # UInt64  |-> hs_len)
  **  ((( &( "ne_len" ) )) # UInt64  |-> ne_len)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "m1" ) )) # UInt64  |-> m1)
  **  ((( &( "search_end" ) )) # Ptr  |-> search_end)
  **  ((( &( "shift1" ) )) # UInt64  |-> shift1)
  **  ((( &( "offset" ) )) # UInt64  |-> offset)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
  **  ((( &( "tmp" ) )) # UInt64  |-> tmp)
|--
  “ (((hs + ((-base) * sizeof(UCHAR))) + (ne_len - 1 ) ) <= length) ”
.

Definition horspool_memmem_refinement_partial_solve_wit_13_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) (table: (@list Z)) (position: Z) (known: Z) (ne: Z) (m1: Z) (search_end: Z) (shift1: Z) (offset: Z) (hs: Z) (tmp: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (m1 >= 15)) (PreH6 : (tmp >= m1)) (PreH7 : (haystack = (base + (hayoff * sizeof(UCHAR) ) ))) (PreH8 : (needle = (base + (needleoff * sizeof(UCHAR) ) ))) (PreH9 : (0 < base)) (PreH10 : ((base + length ) <= UINT_MAX)) (PreH11 : (0 <= hayoff)) (PreH12 : (0 <= needleoff)) (PreH13 : (3 <= ne_len)) (PreH14 : (ne_len <= 256)) (PreH15 : (ne_len <= hs_len)) (PreH16 : (hs_len <= known)) (PreH17 : (known <= haylen)) (PreH18 : (hp_cstring bytes hayoff haylen )) (PreH19 : ((hayoff + haylen ) < length)) (PreH20 : ((needleoff + ne_len ) <= length)) (PreH21 : (length <= INT_MAX)) (PreH22 : (hp_inputs bytes length hayoff haylen needleoff ne_len )) (PreH23 : ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X )) (PreH24 : (ne = needle)) (PreH25 : (m1 = (ne_len - 1 ))) (PreH26 : (2 <= m1)) (PreH27 : (m1 <= 255)) (PreH28 : (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1)))) (PreH29 : (hp_table_final bytes needleoff ne_len table shift1 )) (PreH30 : (1 <= shift1)) (PreH31 : (shift1 <= m1)) (PreH32 : (hp_filter_offset m1 offset )) (PreH33 : (0 <= position)) (PreH34 : (position <= known)) (PreH35 : (hs = (haystack + ((position * sizeof(UCHAR) ) * 1)))) (PreH36 : (hp_no_match_before bytes hayoff haylen needleoff ne_len position )) (PreH37 : (0 <= tmp)) (PreH38 : (tmp <= m1)) (PreH39 : ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 ))))))),
  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
|--
  “ (hs = (base + (hs + ((-base) * sizeof(UCHAR))) )) ”
  &&  “ (ne = (base + needleoff )) ”
  &&  “ (0 <= (hs + ((-base) * sizeof(UCHAR)))) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (0 <= m1) ”
  &&  “ (((hs + ((-base) * sizeof(UCHAR))) + m1 ) <= length) ”
  &&  “ ((needleoff + m1 ) <= length) ”
  &&  “ (retval = 0) ”
  &&  “ (hp_memcmp_result bytes (hs + (((-base) + offset ) * sizeof(UCHAR))) (needleoff + offset ) 8 retval ) ”
  &&  “ (INT_MIN <= retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (m1 >= 15) ”
  &&  “ (tmp >= m1) ”
  &&  “ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= known) ”
  &&  “ (known <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (position)) X ) ”
  &&  “ (ne = needle) ”
  &&  “ (m1 = (ne_len - 1 )) ”
  &&  “ (2 <= m1) ”
  &&  “ (m1 <= 255) ”
  &&  “ (search_end = (haystack + (((known - ne_len ) * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_table_final bytes needleoff ne_len table shift1 ) ”
  &&  “ (1 <= shift1) ”
  &&  “ (shift1 <= m1) ”
  &&  “ (hp_filter_offset m1 offset ) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= known) ”
  &&  “ (hs = (haystack + ((position * sizeof(UCHAR) ) * 1))) ”
  &&  “ (hp_no_match_before bytes hayoff haylen needleoff ne_len position ) ”
  &&  “ (0 <= tmp) ”
  &&  “ (tmp <= m1) ”
  &&  “ ((tmp = m1) -> (((position + ne_len ) <= known) /\ ((hp_hash_at (bytes) (((hayoff + position ) + m1 ))) = (hp_hash_at (bytes) ((needleoff + m1 )))))) ”
  &&  (UCharArray.full base length bytes )
  **  (UCharArray.full ( &( "shift" ) ) 256 table )
.

Definition horspool_memmem_refinement_partial_solve_wit_13 := horspool_memmem_refinement_partial_solve_wit_13_pure -> horspool_memmem_refinement_partial_solve_wit_13_aux.

(* Shallow FunAssertion specs for horspool_memmem_refinement. *)
Definition horspool_memmem_refinement_sig : FuncSig := ([ * void; u64;  * void; u64],  * void)%ctype.

Definition horspool_memmem_refinement_low_level_spec : Spec horspool_memmem_refinement_sig :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (hayoff: Z),
ALL (needleoff: Z),
ALL (haylen: Z),
ALL (X: ((@option Z) -> (unit -> Prop))),
HoareFun ([ * void; u64;  * void; u64],  * void)%ctype
  (fun '(haystack, (hs_len, (needle, ne_len))) =>
  (“ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X ) ”
  &&  (UCharArray.full base length bytes )))
  (fun '(haystack, (hs_len, (needle, ne_len))) retval =>
  (“ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((hp_ptr_result ((base + hayoff )) (retval)))) X ) ”
  &&  (UCharArray.full base length bytes )))
  F.

Definition horspool_memmem_refinement_high_level_spec : Spec horspool_memmem_refinement_sig :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (hayoff: Z),
ALL (needleoff: Z),
ALL (haylen: Z),
HoareFun ([ * void; u64;  * void; u64],  * void)%ctype
  (fun '(haystack, (hs_len, (needle, ne_len))) =>
  (“ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  (UCharArray.full base length bytes )))
  (fun '(haystack, (hs_len, (needle, ne_len))) retval =>
  (“ (hp_result bytes base hayoff haylen needleoff ne_len retval ) ”
  &&  (UCharArray.full base length bytes )))
  F.

Definition horspool_memmem_refinement_low_level_spec_entail_high_level_spec :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (hayoff: Z) (needleoff: Z) (haylen: Z) (haystack: Z) (hs_len: Z) (needle: Z) (ne_len: Z) ,
  (“ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  (UCharArray.full base length bytes ))
|--
EX (base_2: Z) (length_2: Z) (bytes_2: (@list Z)) (hayoff_2: Z) (needleoff_2: Z) (haylen_2: Z) (X: ((@option Z) -> (unit -> Prop))) ,
  (“ (haystack = (base_2 + (hayoff_2 * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base_2 + (needleoff_2 * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base_2) ”
  &&  “ ((base_2 + length_2 ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff_2) ”
  &&  “ (0 <= needleoff_2) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= haylen_2) ”
  &&  “ (hp_cstring bytes_2 hayoff_2 haylen_2 ) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ ((hayoff_2 + haylen_2 ) < length_2) ”
  &&  “ ((needleoff_2 + ne_len ) <= length_2) ”
  &&  “ (length_2 <= INT_MAX) ”
  &&  “ (hp_inputs bytes_2 length_2 hayoff_2 haylen_2 needleoff_2 ne_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes_2) (hayoff_2) (haylen_2) (needleoff_2) (ne_len) (0)) X ) ”
  &&  (UCharArray.full base_2 length_2 bytes_2 ))
  **
  (ALL (retval: Z),
  (“ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((hp_ptr_result ((base_2 + hayoff_2 )) (retval)))) X ) ”
  &&  (UCharArray.full base_2 length_2 bytes_2 ))
  -*
  (“ (hp_result bytes base hayoff haylen needleoff ne_len retval ) ”
  &&  (UCharArray.full base length bytes )))
.

Module Type VC_Correct.


Axiom proof_of_hp_hash2_safety_wit_1 : hp_hash2_safety_wit_1.
Axiom proof_of_hp_hash2_safety_wit_2 : hp_hash2_safety_wit_2.
Axiom proof_of_hp_hash2_safety_wit_3 : hp_hash2_safety_wit_3.
Axiom proof_of_hp_hash2_safety_wit_4 : hp_hash2_safety_wit_4.
Axiom proof_of_hp_hash2_safety_wit_5 : hp_hash2_safety_wit_5.
Axiom proof_of_hp_hash2_safety_wit_6 : hp_hash2_safety_wit_6.
Axiom proof_of_hp_hash2_safety_wit_7 : hp_hash2_safety_wit_7.
Axiom proof_of_hp_hash2_entail_wit_1 : hp_hash2_entail_wit_1.
Axiom proof_of_hp_hash2_return_wit_1 : hp_hash2_return_wit_1.
Axiom proof_of_hp_hash2_partial_solve_wit_1 : hp_hash2_partial_solve_wit_1.
Axiom proof_of_hp_hash2_partial_solve_wit_2 : hp_hash2_partial_solve_wit_2.
Axiom proof_of_horspool_memmem_refinement_safety_wit_1 : horspool_memmem_refinement_safety_wit_1.
Axiom proof_of_horspool_memmem_refinement_safety_wit_2 : horspool_memmem_refinement_safety_wit_2.
Axiom proof_of_horspool_memmem_refinement_safety_wit_3 : horspool_memmem_refinement_safety_wit_3.
Axiom proof_of_horspool_memmem_refinement_safety_wit_4 : horspool_memmem_refinement_safety_wit_4.
Axiom proof_of_horspool_memmem_refinement_safety_wit_5 : horspool_memmem_refinement_safety_wit_5.
Axiom proof_of_horspool_memmem_refinement_safety_wit_6 : horspool_memmem_refinement_safety_wit_6.
Axiom proof_of_horspool_memmem_refinement_safety_wit_7 : horspool_memmem_refinement_safety_wit_7.
Axiom proof_of_horspool_memmem_refinement_safety_wit_8 : horspool_memmem_refinement_safety_wit_8.
Axiom proof_of_horspool_memmem_refinement_safety_wit_9 : horspool_memmem_refinement_safety_wit_9.
Axiom proof_of_horspool_memmem_refinement_safety_wit_10 : horspool_memmem_refinement_safety_wit_10.
Axiom proof_of_horspool_memmem_refinement_safety_wit_11 : horspool_memmem_refinement_safety_wit_11.
Axiom proof_of_horspool_memmem_refinement_safety_wit_12 : horspool_memmem_refinement_safety_wit_12.
Axiom proof_of_horspool_memmem_refinement_safety_wit_13 : horspool_memmem_refinement_safety_wit_13.
Axiom proof_of_horspool_memmem_refinement_safety_wit_14 : horspool_memmem_refinement_safety_wit_14.
Axiom proof_of_horspool_memmem_refinement_safety_wit_15 : horspool_memmem_refinement_safety_wit_15.
Axiom proof_of_horspool_memmem_refinement_safety_wit_16 : horspool_memmem_refinement_safety_wit_16.
Axiom proof_of_horspool_memmem_refinement_safety_wit_17 : horspool_memmem_refinement_safety_wit_17.
Axiom proof_of_horspool_memmem_refinement_safety_wit_18 : horspool_memmem_refinement_safety_wit_18.
Axiom proof_of_horspool_memmem_refinement_safety_wit_19 : horspool_memmem_refinement_safety_wit_19.
Axiom proof_of_horspool_memmem_refinement_safety_wit_20 : horspool_memmem_refinement_safety_wit_20.
Axiom proof_of_horspool_memmem_refinement_safety_wit_21 : horspool_memmem_refinement_safety_wit_21.
Axiom proof_of_horspool_memmem_refinement_safety_wit_22 : horspool_memmem_refinement_safety_wit_22.
Axiom proof_of_horspool_memmem_refinement_safety_wit_23 : horspool_memmem_refinement_safety_wit_23.
Axiom proof_of_horspool_memmem_refinement_safety_wit_24 : horspool_memmem_refinement_safety_wit_24.
Axiom proof_of_horspool_memmem_refinement_safety_wit_25 : horspool_memmem_refinement_safety_wit_25.
Axiom proof_of_horspool_memmem_refinement_safety_wit_26 : horspool_memmem_refinement_safety_wit_26.
Axiom proof_of_horspool_memmem_refinement_safety_wit_27 : horspool_memmem_refinement_safety_wit_27.
Axiom proof_of_horspool_memmem_refinement_entail_wit_1 : horspool_memmem_refinement_entail_wit_1.
Axiom proof_of_horspool_memmem_refinement_entail_wit_2 : horspool_memmem_refinement_entail_wit_2.
Axiom proof_of_horspool_memmem_refinement_entail_wit_3 : horspool_memmem_refinement_entail_wit_3.
Axiom proof_of_horspool_memmem_refinement_entail_wit_4 : horspool_memmem_refinement_entail_wit_4.
Axiom proof_of_horspool_memmem_refinement_entail_wit_5_1 : horspool_memmem_refinement_entail_wit_5_1.
Axiom proof_of_horspool_memmem_refinement_entail_wit_5_2 : horspool_memmem_refinement_entail_wit_5_2.
Axiom proof_of_horspool_memmem_refinement_entail_wit_6 : horspool_memmem_refinement_entail_wit_6.
Axiom proof_of_horspool_memmem_refinement_entail_wit_7 : horspool_memmem_refinement_entail_wit_7.
Axiom proof_of_horspool_memmem_refinement_entail_wit_8 : horspool_memmem_refinement_entail_wit_8.
Axiom proof_of_horspool_memmem_refinement_entail_wit_9_1 : horspool_memmem_refinement_entail_wit_9_1.
Axiom proof_of_horspool_memmem_refinement_entail_wit_9_2 : horspool_memmem_refinement_entail_wit_9_2.
Axiom proof_of_horspool_memmem_refinement_entail_wit_10_1 : horspool_memmem_refinement_entail_wit_10_1.
Axiom proof_of_horspool_memmem_refinement_entail_wit_10_2 : horspool_memmem_refinement_entail_wit_10_2.
Axiom proof_of_horspool_memmem_refinement_entail_wit_10_3 : horspool_memmem_refinement_entail_wit_10_3.
Axiom proof_of_horspool_memmem_refinement_entail_wit_10_4 : horspool_memmem_refinement_entail_wit_10_4.
Axiom proof_of_horspool_memmem_refinement_entail_wit_10_5 : horspool_memmem_refinement_entail_wit_10_5.
Axiom proof_of_horspool_memmem_refinement_entail_wit_11_1 : horspool_memmem_refinement_entail_wit_11_1.
Axiom proof_of_horspool_memmem_refinement_entail_wit_11_2 : horspool_memmem_refinement_entail_wit_11_2.
Axiom proof_of_horspool_memmem_refinement_return_wit_1 : horspool_memmem_refinement_return_wit_1.
Axiom proof_of_horspool_memmem_refinement_return_wit_2 : horspool_memmem_refinement_return_wit_2.
Axiom proof_of_horspool_memmem_refinement_return_wit_3 : horspool_memmem_refinement_return_wit_3.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_1 : horspool_memmem_refinement_partial_solve_wit_1.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_2_pure : horspool_memmem_refinement_partial_solve_wit_2_pure.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_2 : horspool_memmem_refinement_partial_solve_wit_2.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_3 : horspool_memmem_refinement_partial_solve_wit_3.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_4_pure : horspool_memmem_refinement_partial_solve_wit_4_pure.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_4 : horspool_memmem_refinement_partial_solve_wit_4.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_5 : horspool_memmem_refinement_partial_solve_wit_5.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_6_pure : horspool_memmem_refinement_partial_solve_wit_6_pure.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_6 : horspool_memmem_refinement_partial_solve_wit_6.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_7 : horspool_memmem_refinement_partial_solve_wit_7.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_8_pure : horspool_memmem_refinement_partial_solve_wit_8_pure.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_8 : horspool_memmem_refinement_partial_solve_wit_8.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_9_pure : horspool_memmem_refinement_partial_solve_wit_9_pure.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_9 : horspool_memmem_refinement_partial_solve_wit_9.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_10 : horspool_memmem_refinement_partial_solve_wit_10.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_11_pure : horspool_memmem_refinement_partial_solve_wit_11_pure.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_11 : horspool_memmem_refinement_partial_solve_wit_11.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_12_pure : horspool_memmem_refinement_partial_solve_wit_12_pure.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_12 : horspool_memmem_refinement_partial_solve_wit_12.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_13_pure : horspool_memmem_refinement_partial_solve_wit_13_pure.
Axiom proof_of_horspool_memmem_refinement_partial_solve_wit_13 : horspool_memmem_refinement_partial_solve_wit_13.
Axiom proof_of_horspool_memmem_refinement_low_level_spec_entail_high_level_spec : horspool_memmem_refinement_low_level_spec_entail_high_level_spec.

End VC_Correct.
