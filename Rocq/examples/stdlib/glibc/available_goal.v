From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.stdlib.glibc Require Import available_c_program.
From SimpleC.EE.stdlib.glibc Require Import available_c_program_spec.
Import available_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.two_way_dynamic_lib.
Local Open Scope sac_scope.

(*----- Function available -----*)

Definition available_safety_wit_1 :=
forall (bytes: (@list Z)) (total: Z) (known: Z) (h: Z) (h_l: Z) (j: Z) (n_l: Z)  (PreH1 : ((j + n_l ) <= known)) (PreH2 : (0 <= known)) (PreH3 : (known <= total)) (PreH4 : (total <= INT_MAX)) (PreH5 : (0 <= j)) (PreH6 : (j <= known)) (PreH7 : (0 < n_l)) (PreH8 : (n_l <= INT_MAX)) (PreH9 : (tw_nonzero_bytes bytes )),
  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "h_l" ) )) # Ptr  |-> h_l)
  **  ((( &( "j" ) )) # UInt64  |-> j)
  **  ((( &( "n_l" ) )) # UInt64  |-> n_l)
  **  ((h_l) # UInt64  |-> known)
  **  (UCharArray.full h total bytes )
  **  (tw_terminator h total )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition available_safety_wit_2 :=
forall (bytes: (@list Z)) (total: Z) (known: Z) (h: Z) (h_l: Z) (j: Z) (n_l: Z)  (PreH1 : ((j + n_l ) > known)) (PreH2 : (0 <= known)) (PreH3 : (known <= total)) (PreH4 : (total <= INT_MAX)) (PreH5 : (0 <= j)) (PreH6 : (j <= known)) (PreH7 : (0 < n_l)) (PreH8 : (n_l <= INT_MAX)) (PreH9 : (tw_nonzero_bytes bytes )),
  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "h_l" ) )) # Ptr  |-> h_l)
  **  ((( &( "j" ) )) # UInt64  |-> j)
  **  ((( &( "n_l" ) )) # UInt64  |-> n_l)
  **  ((h_l) # UInt64  |-> known)
  **  (UCharArray.full h total bytes )
  **  (tw_terminator h total )
|--
  “ (512 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 512) ”
.

Definition available_return_wit_1 :=
forall (bytes: (@list Z)) (total: Z) (known: Z) (h: Z) (h_l: Z) (j: Z) (n_l: Z) (retval: Z)  (PreH1 : ((j + n_l ) > (known + retval ))) (PreH2 : (tw_probe_result total known (n_l + 512 ) retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= (n_l + 512 ))) (PreH5 : ((known + retval ) <= total)) (PreH6 : ((retval < (n_l + 512 )) -> ((known + retval ) = total))) (PreH7 : ((j + n_l ) > known)) (PreH8 : (0 <= known)) (PreH9 : (known <= total)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= known)) (PreH13 : (0 < n_l)) (PreH14 : (n_l <= INT_MAX)) (PreH15 : (tw_nonzero_bytes bytes )),
  (UCharArray.full h total bytes )
  **  (tw_terminator h total )
  **  ((h_l) # UInt64  |-> (known + retval ))
|--
  EX (next: Z) ,
  “ (known <= next) ”
  &&  “ (next <= total) ”
  &&  “ (0 = 0) ”
  &&  “ (next = total) ”
  &&  “ (total < (j + n_l )) ”
  &&  ((h_l) # UInt64  |-> next)
  **  (UCharArray.full h total bytes )
  **  (tw_terminator h total )
.

Definition available_return_wit_2 :=
forall (bytes: (@list Z)) (total: Z) (known: Z) (h: Z) (h_l: Z) (j: Z) (n_l: Z) (retval: Z)  (PreH1 : ((j + n_l ) <= (known + retval ))) (PreH2 : (tw_probe_result total known (n_l + 512 ) retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= (n_l + 512 ))) (PreH5 : ((known + retval ) <= total)) (PreH6 : ((retval < (n_l + 512 )) -> ((known + retval ) = total))) (PreH7 : ((j + n_l ) > known)) (PreH8 : (0 <= known)) (PreH9 : (known <= total)) (PreH10 : (total <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= known)) (PreH13 : (0 < n_l)) (PreH14 : (n_l <= INT_MAX)) (PreH15 : (tw_nonzero_bytes bytes )),
  (UCharArray.full h total bytes )
  **  (tw_terminator h total )
  **  ((h_l) # UInt64  |-> (known + retval ))
|--
  EX (next: Z) ,
  “ (known <= next) ”
  &&  “ (next <= total) ”
  &&  “ (1 = 1) ”
  &&  “ ((j + n_l ) <= next) ”
  &&  ((h_l) # UInt64  |-> next)
  **  (UCharArray.full h total bytes )
  **  (tw_terminator h total )
.

Definition available_return_wit_3 :=
forall (bytes: (@list Z)) (total: Z) (known: Z) (h: Z) (h_l: Z) (j: Z) (n_l: Z)  (PreH1 : ((j + n_l ) <= known)) (PreH2 : (0 <= known)) (PreH3 : (known <= total)) (PreH4 : (total <= INT_MAX)) (PreH5 : (0 <= j)) (PreH6 : (j <= known)) (PreH7 : (0 < n_l)) (PreH8 : (n_l <= INT_MAX)) (PreH9 : (tw_nonzero_bytes bytes )),
  ((h_l) # UInt64  |-> known)
  **  (UCharArray.full h total bytes )
  **  (tw_terminator h total )
|--
  EX (next: Z) ,
  “ (known <= next) ”
  &&  “ (next <= total) ”
  &&  “ (1 = 1) ”
  &&  “ ((j + n_l ) <= next) ”
  &&  ((h_l) # UInt64  |-> next)
  **  (UCharArray.full h total bytes )
  **  (tw_terminator h total )
.

Definition available_partial_solve_wit_1 :=
forall (bytes: (@list Z)) (total: Z) (known: Z) (h: Z) (h_l: Z) (j: Z) (n_l: Z)  (PreH1 : ((j + n_l ) > known)) (PreH2 : (0 <= known)) (PreH3 : (known <= total)) (PreH4 : (total <= INT_MAX)) (PreH5 : (0 <= j)) (PreH6 : (j <= known)) (PreH7 : (0 < n_l)) (PreH8 : (n_l <= INT_MAX)) (PreH9 : (tw_nonzero_bytes bytes )),
  ((h_l) # UInt64  |-> known)
  **  (UCharArray.full h total bytes )
  **  (tw_terminator h total )
|--
  “ ((h + (known * sizeof(UCHAR))) = (h + known )) ”
  &&  “ (0 <= known) ”
  &&  “ (known <= total) ”
  &&  “ (total <= INT_MAX) ”
  &&  “ (0 <= (n_l + 512 )) ”
  &&  “ ((n_l + 512 ) <= UINT64_MAX) ”
  &&  “ (tw_nonzero_bytes bytes ) ”
  &&  “ ((j + n_l ) > known) ”
  &&  “ (0 <= known) ”
  &&  “ (known <= total) ”
  &&  “ (total <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= known) ”
  &&  “ (0 < n_l) ”
  &&  “ (n_l <= INT_MAX) ”
  &&  “ (tw_nonzero_bytes bytes ) ”
  &&  (UCharArray.full h total bytes )
  **  (tw_terminator h total )
  **  ((h_l) # UInt64  |-> known)
.

Module Type VC_Correct.


Axiom proof_of_available_safety_wit_1 : available_safety_wit_1.
Axiom proof_of_available_safety_wit_2 : available_safety_wit_2.
Axiom proof_of_available_return_wit_1 : available_return_wit_1.
Axiom proof_of_available_return_wit_2 : available_return_wit_2.
Axiom proof_of_available_return_wit_3 : available_return_wit_3.
Axiom proof_of_available_partial_solve_wit_1 : available_partial_solve_wit_1.

End VC_Correct.
