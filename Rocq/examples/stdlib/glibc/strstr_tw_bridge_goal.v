From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.stdlib.glibc Require Import strstr_tw_bridge_c_program.
From SimpleC.EE.stdlib.glibc Require Import strstr_tw_bridge_c_program_spec.
Import strstr_tw_bridge_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.strstr_tw_bridge_lib.
Local Open Scope sac_scope.

(*----- Function strstr_tw_bridge -----*)

Definition strstr_tw_bridge_entail_wit_1 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (known: Z) (ne: Z) (nl: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no nl )) (PreH6 : (256 < nl)) (PreH7 : (nl <= known)) (PreH8 : (known <= hl)),
  (UCharArray.full base length bytes )
|--
  “ (hs = (base + ho )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  “ (256 < nl) ”
  &&  “ (nl <= known) ”
  &&  “ (known <= hl) ”
  &&  “ (tw_nonzero_bytes ((@sublist Z) (ho) ((ho + hl )) (bytes)) ) ”
  &&  (UCharArray.full hs hl ((@sublist Z) (ho) ((ho + hl )) (bytes)) )
  **  (UCharArray.full ne nl ((@sublist Z) (no) ((no + nl )) (bytes)) )
  **  (tw_terminator hs hl )
  **  (gs_tw_frame base length bytes ho hl no nl )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (known: Z) (ne: Z) (nl: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no nl )) (PreH6 : (256 < nl)) (PreH7 : (nl <= known)) (PreH8 : (known <= hl)),
  (UCharArray.full base length bytes )
|--
  “ (tw_nonzero_bytes ((@sublist Z) (ho) ((ho + hl )) (bytes)) ) ”
  &&  (UCharArray.full hs hl ((@sublist Z) (ho) ((ho + hl )) (bytes)) )
  **  (UCharArray.full ne nl ((@sublist Z) (no) ((no + nl )) (bytes)) )
  **  (tw_terminator hs hl )
  **  (gs_tw_frame base length bytes ho hl no nl )
).

Definition strstr_tw_bridge_entail_wit_1_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (known: Z) (ne: Z) (nl: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no nl )) (PreH6 : (256 < nl)) (PreH7 : (nl <= known)) (PreH8 : (known <= hl)),
  (UCharArray.full base length bytes )
|--
  “ (tw_nonzero_bytes ((@sublist Z) (ho) ((ho + hl )) (bytes)) ) ”
.

Definition strstr_tw_bridge_entail_wit_1_split_goal_spatial :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (hs: Z) (known: Z) (ne: Z) (nl: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no nl )) (PreH6 : (256 < nl)) (PreH7 : (nl <= known)) (PreH8 : (known <= hl)),
  (UCharArray.full base length bytes )
|--
  (UCharArray.full hs hl ((@sublist Z) (ho) ((ho + hl )) (bytes)) )
  **  (UCharArray.full ne nl ((@sublist Z) (no) ((no + nl )) (bytes)) )
  **  (tw_terminator hs hl )
  **  (gs_tw_frame base length bytes ho hl no nl )
.

Definition strstr_tw_bridge_entail_wit_2 :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (hs: Z) (ne: Z) (known: Z) (retval: Z) (ret: (@option Z))  (PreH1 : (match_post ((@sublist Z) (ho) ((ho + hl )) (bytes)) ((@sublist Z) (no) ((no + nl )) (bytes)) ret )) (PreH2 : ((uchar_ptr_option_repr (hs) (retval) (sizeof(UCHAR))) = ret)) (PreH3 : (hs = (base + ho ))) (PreH4 : (ne = (base + no ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no nl )) (PreH8 : (256 < nl)) (PreH9 : (nl <= known)) (PreH10 : (known <= hl)) (PreH11 : (tw_nonzero_bytes ((@sublist Z) (ho) ((ho + hl )) (bytes)) )),
  (UCharArray.full hs hl ((@sublist Z) (ho) ((ho + hl )) (bytes)) )
  **  (UCharArray.full ne nl ((@sublist Z) (no) ((no + nl )) (bytes)) )
  **  (tw_terminator hs hl )
  **  (gs_tw_frame base length bytes ho hl no nl )
|--
  “ (hs = (base + ho )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (nl <= known) ”
  &&  “ (known <= hl) ”
  &&  “ (hp_result bytes base ho hl no nl retval ) ”
  &&  (UCharArray.full base length bytes )
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (hs: Z) (ne: Z) (known: Z) (retval: Z) (ret: (@option Z))  (PreH1 : (match_post ((@sublist Z) (ho) ((ho + hl )) (bytes)) ((@sublist Z) (no) ((no + nl )) (bytes)) ret )) (PreH2 : ((uchar_ptr_option_repr (hs) (retval) (sizeof(UCHAR))) = ret)) (PreH3 : (hs = (base + ho ))) (PreH4 : (ne = (base + no ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no nl )) (PreH8 : (256 < nl)) (PreH9 : (nl <= known)) (PreH10 : (known <= hl)) (PreH11 : (tw_nonzero_bytes ((@sublist Z) (ho) ((ho + hl )) (bytes)) )),
  (UCharArray.full hs hl ((@sublist Z) (ho) ((ho + hl )) (bytes)) )
  **  (UCharArray.full ne nl ((@sublist Z) (no) ((no + nl )) (bytes)) )
  **  (tw_terminator hs hl )
  **  (gs_tw_frame base length bytes ho hl no nl )
|--
  “ (hp_result bytes base ho hl no nl retval ) ”
  &&  (UCharArray.full base length bytes )
).

Definition strstr_tw_bridge_entail_wit_2_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (hs: Z) (ne: Z) (known: Z) (retval: Z) (ret: (@option Z))  (PreH1 : (match_post ((@sublist Z) (ho) ((ho + hl )) (bytes)) ((@sublist Z) (no) ((no + nl )) (bytes)) ret )) (PreH2 : ((uchar_ptr_option_repr (hs) (retval) (sizeof(UCHAR))) = ret)) (PreH3 : (hs = (base + ho ))) (PreH4 : (ne = (base + no ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no nl )) (PreH8 : (256 < nl)) (PreH9 : (nl <= known)) (PreH10 : (known <= hl)) (PreH11 : (tw_nonzero_bytes ((@sublist Z) (ho) ((ho + hl )) (bytes)) )),
  (UCharArray.full hs hl ((@sublist Z) (ho) ((ho + hl )) (bytes)) )
  **  (UCharArray.full ne nl ((@sublist Z) (no) ((no + nl )) (bytes)) )
  **  (tw_terminator hs hl )
  **  (gs_tw_frame base length bytes ho hl no nl )
|--
  “ (hp_result bytes base ho hl no nl retval ) ”
.

Definition strstr_tw_bridge_entail_wit_2_split_goal_spatial :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (hs: Z) (ne: Z) (known: Z) (retval: Z) (ret: (@option Z))  (PreH1 : (match_post ((@sublist Z) (ho) ((ho + hl )) (bytes)) ((@sublist Z) (no) ((no + nl )) (bytes)) ret )) (PreH2 : ((uchar_ptr_option_repr (hs) (retval) (sizeof(UCHAR))) = ret)) (PreH3 : (hs = (base + ho ))) (PreH4 : (ne = (base + no ))) (PreH5 : (0 < base)) (PreH6 : ((base + length ) <= UINT_MAX)) (PreH7 : (gs_inputs bytes length ho hl no nl )) (PreH8 : (256 < nl)) (PreH9 : (nl <= known)) (PreH10 : (known <= hl)) (PreH11 : (tw_nonzero_bytes ((@sublist Z) (ho) ((ho + hl )) (bytes)) )),
  (UCharArray.full hs hl ((@sublist Z) (ho) ((ho + hl )) (bytes)) )
  **  (UCharArray.full ne nl ((@sublist Z) (no) ((no + nl )) (bytes)) )
  **  (tw_terminator hs hl )
  **  (gs_tw_frame base length bytes ho hl no nl )
|--
  (UCharArray.full base length bytes )
.

Definition strstr_tw_bridge_return_wit_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (hs: Z) (ne: Z) (known: Z) (r: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (nl <= known)) (PreH4 : (known <= hl)) (PreH5 : (hp_result bytes base ho hl no nl r )),
  (UCharArray.full base length bytes )
|--
  “ (hp_result bytes base ho hl no nl r ) ”
  &&  (UCharArray.full base length bytes )
.

Definition strstr_tw_bridge_partial_solve_wit_1_pure :=
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (hs: Z) (ne: Z) (known: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no nl )) (PreH6 : (256 < nl)) (PreH7 : (nl <= known)) (PreH8 : (known <= hl)) (PreH9 : (tw_nonzero_bytes ((@sublist Z) (ho) ((ho + hl )) (bytes)) )),
  ((( &( "r" ) )) # Ptr  |->_)
  **  ((( &( "nl" ) )) # Int  |-> nl)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "known" ) )) # UInt64  |-> known)
  **  (UCharArray.full hs hl ((@sublist Z) (ho) ((ho + hl )) (bytes)) )
  **  (UCharArray.full ne nl ((@sublist Z) (no) ((no + nl )) (bytes)) )
  **  (tw_terminator hs hl )
  **  (gs_tw_frame base length bytes ho hl no nl )
|--
  “ ((base + no ) > 0) ”
  &&  “ ((base + ho ) > 0) ”
  &&  “ (hl <= INT_MAX) ”
) \/
(
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (hs: Z) (ne: Z) (known: Z)  (PreH1 : (known <= UINT64_MAX)) (PreH2 : (known >= 0)) (PreH3 : (nl <= INT_MAX)) (PreH4 : (nl >= INT_MIN)) (PreH5 : (hs = (base + ho ))) (PreH6 : (ne = (base + no ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (gs_inputs bytes length ho hl no nl )) (PreH10 : (256 < nl)) (PreH11 : (nl <= known)) (PreH12 : (known <= hl)) (PreH13 : (tw_nonzero_bytes ((@sublist Z) (ho) ((ho + hl )) (bytes)) )),
  ((( &( "r" ) )) # Ptr  |->_)
  **  ((( &( "nl" ) )) # Int  |-> nl)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "known" ) )) # UInt64  |-> known)
  **  (UCharArray.full hs hl ((@sublist Z) (ho) ((ho + hl )) (bytes)) )
  **  (UCharArray.full ne nl ((@sublist Z) (no) ((no + nl )) (bytes)) )
  **  (tw_terminator hs hl )
  **  (gs_tw_frame base length bytes ho hl no nl )
|--
  “ (hl <= INT_MAX) ”
  &&  “ ((base + ho ) > 0) ”
  &&  “ ((base + no ) > 0) ”
).

Definition strstr_tw_bridge_partial_solve_wit_1_pure_split_goal_1 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (hs: Z) (ne: Z) (known: Z)  (PreH1 : (known <= UINT64_MAX)) (PreH2 : (known >= 0)) (PreH3 : (nl <= INT_MAX)) (PreH4 : (nl >= INT_MIN)) (PreH5 : (hs = (base + ho ))) (PreH6 : (ne = (base + no ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (gs_inputs bytes length ho hl no nl )) (PreH10 : (256 < nl)) (PreH11 : (nl <= known)) (PreH12 : (known <= hl)) (PreH13 : (tw_nonzero_bytes ((@sublist Z) (ho) ((ho + hl )) (bytes)) )),
  ((( &( "r" ) )) # Ptr  |->_)
  **  ((( &( "nl" ) )) # Int  |-> nl)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "known" ) )) # UInt64  |-> known)
  **  (UCharArray.full hs hl ((@sublist Z) (ho) ((ho + hl )) (bytes)) )
  **  (UCharArray.full ne nl ((@sublist Z) (no) ((no + nl )) (bytes)) )
  **  (tw_terminator hs hl )
  **  (gs_tw_frame base length bytes ho hl no nl )
|--
  “ (hl <= INT_MAX) ”
.

Definition strstr_tw_bridge_partial_solve_wit_1_pure_split_goal_2 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (hs: Z) (ne: Z) (known: Z)  (PreH1 : (known <= UINT64_MAX)) (PreH2 : (known >= 0)) (PreH3 : (nl <= INT_MAX)) (PreH4 : (nl >= INT_MIN)) (PreH5 : (hs = (base + ho ))) (PreH6 : (ne = (base + no ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (gs_inputs bytes length ho hl no nl )) (PreH10 : (256 < nl)) (PreH11 : (nl <= known)) (PreH12 : (known <= hl)) (PreH13 : (tw_nonzero_bytes ((@sublist Z) (ho) ((ho + hl )) (bytes)) )),
  ((( &( "r" ) )) # Ptr  |->_)
  **  ((( &( "nl" ) )) # Int  |-> nl)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "known" ) )) # UInt64  |-> known)
  **  (UCharArray.full hs hl ((@sublist Z) (ho) ((ho + hl )) (bytes)) )
  **  (UCharArray.full ne nl ((@sublist Z) (no) ((no + nl )) (bytes)) )
  **  (tw_terminator hs hl )
  **  (gs_tw_frame base length bytes ho hl no nl )
|--
  “ ((base + ho ) > 0) ”
.

Definition strstr_tw_bridge_partial_solve_wit_1_pure_split_goal_3 :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (hs: Z) (ne: Z) (known: Z)  (PreH1 : (known <= UINT64_MAX)) (PreH2 : (known >= 0)) (PreH3 : (nl <= INT_MAX)) (PreH4 : (nl >= INT_MIN)) (PreH5 : (hs = (base + ho ))) (PreH6 : (ne = (base + no ))) (PreH7 : (0 < base)) (PreH8 : ((base + length ) <= UINT_MAX)) (PreH9 : (gs_inputs bytes length ho hl no nl )) (PreH10 : (256 < nl)) (PreH11 : (nl <= known)) (PreH12 : (known <= hl)) (PreH13 : (tw_nonzero_bytes ((@sublist Z) (ho) ((ho + hl )) (bytes)) )),
  ((( &( "r" ) )) # Ptr  |->_)
  **  ((( &( "nl" ) )) # Int  |-> nl)
  **  ((( &( "hs" ) )) # Ptr  |-> hs)
  **  ((( &( "ne" ) )) # Ptr  |-> ne)
  **  ((( &( "known" ) )) # UInt64  |-> known)
  **  (UCharArray.full hs hl ((@sublist Z) (ho) ((ho + hl )) (bytes)) )
  **  (UCharArray.full ne nl ((@sublist Z) (no) ((no + nl )) (bytes)) )
  **  (tw_terminator hs hl )
  **  (gs_tw_frame base length bytes ho hl no nl )
|--
  “ ((base + no ) > 0) ”
.

Definition strstr_tw_bridge_partial_solve_wit_1_aux :=
forall (base: Z) (length: Z) (bytes: (@list Z)) (ho: Z) (hl: Z) (no: Z) (nl: Z) (hs: Z) (ne: Z) (known: Z)  (PreH1 : (hs = (base + ho ))) (PreH2 : (ne = (base + no ))) (PreH3 : (0 < base)) (PreH4 : ((base + length ) <= UINT_MAX)) (PreH5 : (gs_inputs bytes length ho hl no nl )) (PreH6 : (256 < nl)) (PreH7 : (nl <= known)) (PreH8 : (known <= hl)) (PreH9 : (tw_nonzero_bytes ((@sublist Z) (ho) ((ho + hl )) (bytes)) )),
  (UCharArray.full hs hl ((@sublist Z) (ho) ((ho + hl )) (bytes)) )
  **  (UCharArray.full ne nl ((@sublist Z) (no) ((no + nl )) (bytes)) )
  **  (tw_terminator hs hl )
  **  (gs_tw_frame base length bytes ho hl no nl )
|--
  “ (tw_nonzero_bytes ((@sublist Z) (ho) ((ho + hl )) (bytes)) ) ”
  &&  “ (nl <= known) ”
  &&  “ (known <= hl) ”
  &&  “ (nl = nl) ”
  &&  “ (32 < nl) ”
  &&  “ (nl <= hl) ”
  &&  “ (hl <= INT_MAX) ”
  &&  “ (hs > 0) ”
  &&  “ (ne > 0) ”
  &&  “ (hs = (base + ho )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  “ (256 < nl) ”
  &&  “ (nl <= known) ”
  &&  “ (known <= hl) ”
  &&  “ (tw_nonzero_bytes ((@sublist Z) (ho) ((ho + hl )) (bytes)) ) ”
  &&  (UCharArray.full hs hl ((@sublist Z) (ho) ((ho + hl )) (bytes)) )
  **  (UCharArray.full ne nl ((@sublist Z) (no) ((no + nl )) (bytes)) )
  **  (tw_terminator hs hl )
  **  (gs_tw_frame base length bytes ho hl no nl )
.

Definition strstr_tw_bridge_partial_solve_wit_1 := strstr_tw_bridge_partial_solve_wit_1_pure -> strstr_tw_bridge_partial_solve_wit_1_aux.

Module Type VC_Correct.


Axiom proof_of_strstr_tw_bridge_entail_wit_1 : strstr_tw_bridge_entail_wit_1.
Axiom proof_of_strstr_tw_bridge_entail_wit_2 : strstr_tw_bridge_entail_wit_2.
Axiom proof_of_strstr_tw_bridge_return_wit_1 : strstr_tw_bridge_return_wit_1.
Axiom proof_of_strstr_tw_bridge_partial_solve_wit_1_pure : strstr_tw_bridge_partial_solve_wit_1_pure.
Axiom proof_of_strstr_tw_bridge_partial_solve_wit_1 : strstr_tw_bridge_partial_solve_wit_1.

End VC_Correct.
