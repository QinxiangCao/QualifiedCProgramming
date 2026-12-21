From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.stdlib.glibc Require Import memmove_bytes_c_program.
From SimpleC.EE.stdlib.glibc Require Import memmove_bytes_c_program_spec.
Import memmove_bytes_c_program_spec.ProgramPredicates.
Import Snaive_C_Rules64.
Require Import SimpleC.EE.stdlib.glibc.memmove_lib.
Local Open Scope sac_scope.

(*----- Function mm_load_byte -----*)

Definition mm_load_byte_entail_wit_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (p: Z)  (PreH1 : (0 <= n1)) (PreH2 : (0 <= n2)) (PreH3 : (mm_in p b1 n1 b2 n2 )) (PreH4 : (mm_initialized m p )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  (EX (v: Z) ,
  “ ((mm_lookup (m) (p)) = ((@Some Z) (v))) ”
  &&  “ (b2 <= p) ”
  &&  “ (p < (b2 + n2 )) ”
  &&  “ (((@Znth (@option Z)) ((p + ((-b2) * sizeof(UCHAR)))) ((mm_cells (b2) (n2) (m))) ((@None Z))) = ((@Some Z) (v))) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  ((p) # UChar  |-> v)
  **  (UCharArray.mixed_missing_i p 0 (b2 - p ) ((b2 + n2 ) - p ) (mm_cells (b2) (n2) (m)) ))
  ||
  (EX (v: Z) ,
  “ ((mm_lookup (m) (p)) = ((@Some Z) (v))) ”
  &&  “ (b1 <= p) ”
  &&  “ (p < (b1 + n1 )) ”
  &&  “ (((@Znth (@option Z)) ((p + ((-b1) * sizeof(UCHAR)))) ((mm_cells (b1) (n1) (m))) ((@None Z))) = ((@Some Z) (v))) ”
  &&  ((p) # UChar  |-> v)
  **  (UCharArray.mixed_missing_i p 0 (b1 - p ) ((b1 + n1 ) - p ) (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))
.

Definition mm_load_byte_return_wit_1 :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (p: Z) (v: Z)  (PreH1 : ((mm_lookup (m) (p)) = ((@Some Z) (v)))) (PreH2 : (b1 <= p)) (PreH3 : (p < (b1 + n1 ))) (PreH4 : (((@Znth (@option Z)) ((p + ((-b1) * sizeof(UCHAR)))) ((mm_cells (b1) (n1) (m))) ((@None Z))) = ((@Some Z) (v)))),
  ((p) # UChar  |-> v)
  **  (UCharArray.mixed_missing_i p 0 (b1 - p ) ((b1 + n1 ) - p ) (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  “ ((mm_lookup (m) (p)) = ((@Some Z) (v))) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 255) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
) \/
(
forall (b1: Z) (n1: Z) (m: mm_memory) (p: Z) (v: Z)  (PreH1 : ((mm_lookup (m) (p)) = ((@Some Z) (v)))) (PreH2 : (b1 <= p)) (PreH3 : (p < (b1 + n1 ))) (PreH4 : (((@Znth (@option Z)) ((p + ((-b1) * sizeof(UCHAR)))) ((mm_cells (b1) (n1) (m))) ((@None Z))) = ((@Some Z) (v)))),
  ((p) # UChar  |-> v)
  **  (UCharArray.mixed_missing_i p 0 (b1 - p ) ((b1 + n1 ) - p ) (mm_cells (b1) (n1) (m)) )
|--
  “ (v <= 255) ”
  &&  “ (0 <= v) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
).

Definition mm_load_byte_return_wit_1_split_goal_1 :=
forall (b1: Z) (n1: Z) (m: mm_memory) (p: Z) (v: Z)  (PreH1 : ((mm_lookup (m) (p)) = ((@Some Z) (v)))) (PreH2 : (b1 <= p)) (PreH3 : (p < (b1 + n1 ))) (PreH4 : (((@Znth (@option Z)) ((p + ((-b1) * sizeof(UCHAR)))) ((mm_cells (b1) (n1) (m))) ((@None Z))) = ((@Some Z) (v)))),
  ((p) # UChar  |-> v)
  **  (UCharArray.mixed_missing_i p 0 (b1 - p ) ((b1 + n1 ) - p ) (mm_cells (b1) (n1) (m)) )
|--
  “ (v <= 255) ”
.

Definition mm_load_byte_return_wit_1_split_goal_2 :=
forall (b1: Z) (n1: Z) (m: mm_memory) (p: Z) (v: Z)  (PreH1 : ((mm_lookup (m) (p)) = ((@Some Z) (v)))) (PreH2 : (b1 <= p)) (PreH3 : (p < (b1 + n1 ))) (PreH4 : (((@Znth (@option Z)) ((p + ((-b1) * sizeof(UCHAR)))) ((mm_cells (b1) (n1) (m))) ((@None Z))) = ((@Some Z) (v)))),
  ((p) # UChar  |-> v)
  **  (UCharArray.mixed_missing_i p 0 (b1 - p ) ((b1 + n1 ) - p ) (mm_cells (b1) (n1) (m)) )
|--
  “ (0 <= v) ”
.

Definition mm_load_byte_return_wit_1_split_goal_spatial :=
forall (b1: Z) (n1: Z) (m: mm_memory) (p: Z) (v: Z)  (PreH1 : ((mm_lookup (m) (p)) = ((@Some Z) (v)))) (PreH2 : (b1 <= p)) (PreH3 : (p < (b1 + n1 ))) (PreH4 : (((@Znth (@option Z)) ((p + ((-b1) * sizeof(UCHAR)))) ((mm_cells (b1) (n1) (m))) ((@None Z))) = ((@Some Z) (v)))),
  ((p) # UChar  |-> v)
  **  (UCharArray.mixed_missing_i p 0 (b1 - p ) ((b1 + n1 ) - p ) (mm_cells (b1) (n1) (m)) )
|--
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
.

Definition mm_load_byte_return_wit_2 :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (p: Z) (v: Z)  (PreH1 : ((mm_lookup (m) (p)) = ((@Some Z) (v)))) (PreH2 : (b2 <= p)) (PreH3 : (p < (b2 + n2 ))) (PreH4 : (((@Znth (@option Z)) ((p + ((-b2) * sizeof(UCHAR)))) ((mm_cells (b2) (n2) (m))) ((@None Z))) = ((@Some Z) (v)))),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  ((p) # UChar  |-> v)
  **  (UCharArray.mixed_missing_i p 0 (b2 - p ) ((b2 + n2 ) - p ) (mm_cells (b2) (n2) (m)) )
|--
  “ ((mm_lookup (m) (p)) = ((@Some Z) (v))) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 255) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
) \/
(
forall (b2: Z) (n2: Z) (m: mm_memory) (p: Z) (v: Z)  (PreH1 : ((mm_lookup (m) (p)) = ((@Some Z) (v)))) (PreH2 : (b2 <= p)) (PreH3 : (p < (b2 + n2 ))) (PreH4 : (((@Znth (@option Z)) ((p + ((-b2) * sizeof(UCHAR)))) ((mm_cells (b2) (n2) (m))) ((@None Z))) = ((@Some Z) (v)))),
  ((p) # UChar  |-> v)
  **  (UCharArray.mixed_missing_i p 0 (b2 - p ) ((b2 + n2 ) - p ) (mm_cells (b2) (n2) (m)) )
|--
  “ (v <= 255) ”
  &&  “ (0 <= v) ”
  &&  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
).

Definition mm_load_byte_return_wit_2_split_goal_1 :=
forall (b2: Z) (n2: Z) (m: mm_memory) (p: Z) (v: Z)  (PreH1 : ((mm_lookup (m) (p)) = ((@Some Z) (v)))) (PreH2 : (b2 <= p)) (PreH3 : (p < (b2 + n2 ))) (PreH4 : (((@Znth (@option Z)) ((p + ((-b2) * sizeof(UCHAR)))) ((mm_cells (b2) (n2) (m))) ((@None Z))) = ((@Some Z) (v)))),
  ((p) # UChar  |-> v)
  **  (UCharArray.mixed_missing_i p 0 (b2 - p ) ((b2 + n2 ) - p ) (mm_cells (b2) (n2) (m)) )
|--
  “ (v <= 255) ”
.

Definition mm_load_byte_return_wit_2_split_goal_2 :=
forall (b2: Z) (n2: Z) (m: mm_memory) (p: Z) (v: Z)  (PreH1 : ((mm_lookup (m) (p)) = ((@Some Z) (v)))) (PreH2 : (b2 <= p)) (PreH3 : (p < (b2 + n2 ))) (PreH4 : (((@Znth (@option Z)) ((p + ((-b2) * sizeof(UCHAR)))) ((mm_cells (b2) (n2) (m))) ((@None Z))) = ((@Some Z) (v)))),
  ((p) # UChar  |-> v)
  **  (UCharArray.mixed_missing_i p 0 (b2 - p ) ((b2 + n2 ) - p ) (mm_cells (b2) (n2) (m)) )
|--
  “ (0 <= v) ”
.

Definition mm_load_byte_return_wit_2_split_goal_spatial :=
forall (b2: Z) (n2: Z) (m: mm_memory) (p: Z) (v: Z)  (PreH1 : ((mm_lookup (m) (p)) = ((@Some Z) (v)))) (PreH2 : (b2 <= p)) (PreH3 : (p < (b2 + n2 ))) (PreH4 : (((@Znth (@option Z)) ((p + ((-b2) * sizeof(UCHAR)))) ((mm_cells (b2) (n2) (m))) ((@None Z))) = ((@Some Z) (v)))),
  ((p) # UChar  |-> v)
  **  (UCharArray.mixed_missing_i p 0 (b2 - p ) ((b2 + n2 ) - p ) (mm_cells (b2) (n2) (m)) )
|--
  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
.

(*----- Function mm_store_byte -----*)

Definition mm_store_byte_entail_wit_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (p: Z)  (PreH1 : (0 <= n1)) (PreH2 : (0 <= n2)) (PreH3 : (mm_in p b1 n1 b2 n2 )) (PreH4 : (mm_separated b1 n1 b2 n2 )),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  (“ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (b1 <= p) ”
  &&  “ (p < (b1 + n1 )) ”
  &&  ((p) # UChar  |->_)
  **  (UCharArray.mixed_missing_i p 0 (b1 - p ) ((b1 + n1 ) - p ) (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))
  ||
  (“ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (b2 <= p) ”
  &&  “ (p < (b2 + n2 )) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  ((p) # UChar  |->_)
  **  (UCharArray.mixed_missing_i p 0 (b2 - p ) ((b2 + n2 ) - p ) (mm_cells (b2) (n2) (m)) ))
.

Definition mm_store_byte_return_wit_1 :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (p: Z) (value: Z)  (PreH1 : (0 <= n1)) (PreH2 : (0 <= n2)) (PreH3 : (mm_separated b1 n1 b2 n2 )) (PreH4 : (b1 <= p)) (PreH5 : (p < (b1 + n1 ))),
  ((p) # UChar  |-> value)
  **  (UCharArray.mixed_missing_i p 0 (b1 - p ) ((b1 + n1 ) - p ) (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )
|--
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_write (m) (p) (((@Some Z) (value)))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_write (m) (p) (((@Some Z) (value)))))) )
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (p: Z) (value: Z)  (PreH1 : (0 <= n1)) (PreH2 : (0 <= n2)) (PreH3 : (mm_separated b1 n1 b2 n2 )) (PreH4 : (b1 <= p)) (PreH5 : (p < (b1 + n1 ))),
  ((p) # UChar  |-> value)
  **  (UCharArray.mixed_missing_i p 0 (b1 - p ) ((b1 + n1 ) - p ) (mm_cells (b1) (n1) (m)) )
|--
  “ ((mm_cells (b2) (n2) (m)) = (mm_cells (b2) (n2) ((mm_write (m) (p) (((@Some Z) (value))))))) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_write (m) (p) (((@Some Z) (value)))))) )
).

Definition mm_store_byte_return_wit_1_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (p: Z) (value: Z)  (PreH1 : (0 <= n1)) (PreH2 : (0 <= n2)) (PreH3 : (mm_separated b1 n1 b2 n2 )) (PreH4 : (b1 <= p)) (PreH5 : (p < (b1 + n1 ))),
  ((p) # UChar  |-> value)
  **  (UCharArray.mixed_missing_i p 0 (b1 - p ) ((b1 + n1 ) - p ) (mm_cells (b1) (n1) (m)) )
|--
  “ ((mm_cells (b2) (n2) (m)) = (mm_cells (b2) (n2) ((mm_write (m) (p) (((@Some Z) (value))))))) ”
.

Definition mm_store_byte_return_wit_1_split_goal_spatial :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (p: Z) (value: Z)  (PreH1 : (0 <= n1)) (PreH2 : (0 <= n2)) (PreH3 : (mm_separated b1 n1 b2 n2 )) (PreH4 : (b1 <= p)) (PreH5 : (p < (b1 + n1 ))),
  ((p) # UChar  |-> value)
  **  (UCharArray.mixed_missing_i p 0 (b1 - p ) ((b1 + n1 ) - p ) (mm_cells (b1) (n1) (m)) )
|--
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_write (m) (p) (((@Some Z) (value)))))) )
.

Definition mm_store_byte_return_wit_2 :=
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (p: Z) (value: Z)  (PreH1 : (0 <= n1)) (PreH2 : (0 <= n2)) (PreH3 : (mm_separated b1 n1 b2 n2 )) (PreH4 : (b2 <= p)) (PreH5 : (p < (b2 + n2 ))),
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  ((p) # UChar  |-> value)
  **  (UCharArray.mixed_missing_i p 0 (b2 - p ) ((b2 + n2 ) - p ) (mm_cells (b2) (n2) (m)) )
|--
  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_write (m) (p) (((@Some Z) (value)))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_write (m) (p) (((@Some Z) (value)))))) )
) \/
(
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (p: Z) (value: Z)  (PreH1 : (0 <= n1)) (PreH2 : (0 <= n2)) (PreH3 : (mm_separated b1 n1 b2 n2 )) (PreH4 : (b2 <= p)) (PreH5 : (p < (b2 + n2 ))),
  ((p) # UChar  |-> value)
  **  (UCharArray.mixed_missing_i p 0 (b2 - p ) ((b2 + n2 ) - p ) (mm_cells (b2) (n2) (m)) )
|--
  “ ((mm_cells (b1) (n1) (m)) = (mm_cells (b1) (n1) ((mm_write (m) (p) (((@Some Z) (value))))))) ”
  &&  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_write (m) (p) (((@Some Z) (value)))))) )
).

Definition mm_store_byte_return_wit_2_split_goal_1 :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (p: Z) (value: Z)  (PreH1 : (0 <= n1)) (PreH2 : (0 <= n2)) (PreH3 : (mm_separated b1 n1 b2 n2 )) (PreH4 : (b2 <= p)) (PreH5 : (p < (b2 + n2 ))),
  ((p) # UChar  |-> value)
  **  (UCharArray.mixed_missing_i p 0 (b2 - p ) ((b2 + n2 ) - p ) (mm_cells (b2) (n2) (m)) )
|--
  “ ((mm_cells (b1) (n1) (m)) = (mm_cells (b1) (n1) ((mm_write (m) (p) (((@Some Z) (value))))))) ”
.

Definition mm_store_byte_return_wit_2_split_goal_spatial :=
forall (b1: Z) (n1: Z) (b2: Z) (n2: Z) (m: mm_memory) (p: Z) (value: Z)  (PreH1 : (0 <= n1)) (PreH2 : (0 <= n2)) (PreH3 : (mm_separated b1 n1 b2 n2 )) (PreH4 : (b2 <= p)) (PreH5 : (p < (b2 + n2 ))),
  ((p) # UChar  |-> value)
  **  (UCharArray.mixed_missing_i p 0 (b2 - p ) ((b2 + n2 ) - p ) (mm_cells (b2) (n2) (m)) )
|--
  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_write (m) (p) (((@Some Z) (value)))))) )
.

Module Type VC_Correct.


Axiom proof_of_mm_load_byte_entail_wit_1 : mm_load_byte_entail_wit_1.
Axiom proof_of_mm_load_byte_return_wit_1 : mm_load_byte_return_wit_1.
Axiom proof_of_mm_load_byte_return_wit_2 : mm_load_byte_return_wit_2.
Axiom proof_of_mm_store_byte_entail_wit_1 : mm_store_byte_entail_wit_1.
Axiom proof_of_mm_store_byte_return_wit_1 : mm_store_byte_return_wit_1.
Axiom proof_of_mm_store_byte_return_wit_2 : mm_store_byte_return_wit_2.

End VC_Correct.
