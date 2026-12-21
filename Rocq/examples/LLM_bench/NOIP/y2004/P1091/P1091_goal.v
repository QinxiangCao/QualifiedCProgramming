From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1091 Require Import P1091_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1091 Require Import P1091_c_program_spec.
Import P1091_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1091.P1091_lib.
Local Open Scope sac_scope.

(*----- Function choir_singing -----*)

Definition choir_singing_safety_wit_1 :=
forall (values: (@list Z)) (heights: Z) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (130)) values )) (PreH4 : ((@Forall Z) (Z.ge (230)) values )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "decreasing" ) ) 100 )
  **  (IntArray.undef_full ( &( "increasing" ) ) 100 )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full heights n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition choir_singing_safety_wit_2 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full heights n values )
  **  (IntArray.seg ( &( "increasing" ) ) 0 i left_written )
  **  (IntArray.undef_seg ( &( "increasing" ) ) i n )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.seg ( &( "decreasing" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) i n )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_3 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (IntArray.seg ( &( "increasing" ) ) 0 (i + 1 ) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "increasing" ) ) (i + 1 ) n )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.seg ( &( "decreasing" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) i n )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_4 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (IntArray.seg ( &( "decreasing" ) ) 0 (i + 1 ) ((@app Z) (right_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) (i + 1 ) n )
  **  (IntArray.seg ( &( "increasing" ) ) 0 (i + 1 ) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "increasing" ) ) (i + 1 ) n )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition choir_singing_safety_wit_5 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (IntArray.seg ( &( "decreasing" ) ) 0 (i + 1 ) ((@app Z) (right_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) (i + 1 ) n )
  **  (IntArray.seg ( &( "increasing" ) ) 0 (i + 1 ) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "increasing" ) ) (i + 1 ) n )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_6 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full heights n values )
  **  (IntArray.seg ( &( "increasing" ) ) 0 i left_written )
  **  (IntArray.undef_seg ( &( "increasing" ) ) i n )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.seg ( &( "decreasing" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) i n )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition choir_singing_safety_wit_7 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values i )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition choir_singing_safety_wit_8 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values i )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_9 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : ((-1) <= j)) (PreH6 : (j < i)) (PreH7 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH8 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition choir_singing_safety_wit_10 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) < (Znth i values 0))) (PreH2 : (j >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j left_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j left_values 0) + 1 )) ”
) \/
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) < (Znth i values 0))) (PreH2 : (j >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j left_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j left_values 0) + 1 )) ”
).

Definition choir_singing_safety_wit_10_split_goal_1 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) < (Znth i values 0))) (PreH2 : (j >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j left_values 0) + 1 ) <= INT_MAX) ”
.

Definition choir_singing_safety_wit_10_split_goal_2 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) < (Znth i values 0))) (PreH2 : (j >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((INT_MIN) <= ((Znth j left_values 0) + 1 )) ”
.

Definition choir_singing_safety_wit_11 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) < (Znth i values 0))) (PreH2 : (j >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_12 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j left_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j left_values 0) + 1 )) ”
) \/
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j left_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j left_values 0) + 1 )) ”
).

Definition choir_singing_safety_wit_12_split_goal_1 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j left_values 0) + 1 ) <= INT_MAX) ”
.

Definition choir_singing_safety_wit_12_split_goal_2 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((INT_MIN) <= ((Znth j left_values 0) + 1 )) ”
.

Definition choir_singing_safety_wit_13 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_14 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n ((@replace_Znth Z) (i) (((Znth j left_values 0) + 1 )) (left_values)) )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition choir_singing_safety_wit_15 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n ((@replace_Znth Z) (i) (((Znth j left_values 0) + 1 )) (left_values)) )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_16 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) >= (Znth i values 0))) (PreH2 : (j >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition choir_singing_safety_wit_17 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) >= (Znth i values 0))) (PreH2 : (j >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_18 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) <= (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition choir_singing_safety_wit_19 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) <= (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_20 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((-1) <= j)) (PreH7 : (j < i)) (PreH8 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH9 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition choir_singing_safety_wit_21 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((-1) <= j)) (PreH7 : (j < i)) (PreH8 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH9 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_22 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values i )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition choir_singing_safety_wit_23 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values i )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_24 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= (i + 1 ))) (PreH4 : ((i + 1 ) <= n)) (PreH5 : (ChoirDPLeftPrefix values left_values n )) (PreH6 : (ChoirDPRightSuffix values right_values (i + 1 ) )),
  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition choir_singing_safety_wit_25 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values n )) (PreH7 : (ChoirDPRightSuffix values right_values (i + 1 ) )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition choir_singing_safety_wit_26 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values n )) (PreH7 : (ChoirDPRightSuffix values right_values (i + 1 ) )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_27 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) < (Znth i values 0))) (PreH2 : (j < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j right_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j right_values 0) + 1 )) ”
) \/
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) < (Znth i values 0))) (PreH2 : (j < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j right_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j right_values 0) + 1 )) ”
).

Definition choir_singing_safety_wit_27_split_goal_1 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) < (Znth i values 0))) (PreH2 : (j < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j right_values 0) + 1 ) <= INT_MAX) ”
.

Definition choir_singing_safety_wit_27_split_goal_2 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) < (Znth i values 0))) (PreH2 : (j < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((INT_MIN) <= ((Znth j right_values 0) + 1 )) ”
.

Definition choir_singing_safety_wit_28 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) < (Znth i values 0))) (PreH2 : (j < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_29 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j right_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j right_values 0) + 1 )) ”
) \/
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j right_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j right_values 0) + 1 )) ”
).

Definition choir_singing_safety_wit_29_split_goal_1 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j right_values 0) + 1 ) <= INT_MAX) ”
.

Definition choir_singing_safety_wit_29_split_goal_2 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((INT_MIN) <= ((Znth j right_values 0) + 1 )) ”
.

Definition choir_singing_safety_wit_30 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_31 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n ((@replace_Znth Z) (i) (((Znth j right_values 0) + 1 )) (right_values)) )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition choir_singing_safety_wit_32 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n ((@replace_Znth Z) (i) (((Znth j right_values 0) + 1 )) (right_values)) )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_33 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) >= (Znth i values 0))) (PreH2 : (j < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition choir_singing_safety_wit_34 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) >= (Znth i values 0))) (PreH2 : (j < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_35 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) <= (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition choir_singing_safety_wit_36 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) <= (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_37 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirRightInnerProgress values right_values i j )),
  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition choir_singing_safety_wit_38 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirRightInnerProgress values right_values i j )),
  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_39 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values n )) (PreH7 : (ChoirDPRightSuffix values right_values (i + 1 ) )),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition choir_singing_safety_wit_40 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values n )) (PreH7 : (ChoirDPRightSuffix values right_values (i + 1 ) )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition choir_singing_safety_wit_41 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= best)) (PreH7 : (best <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirDPRightSuffix values right_values 0 )) (PreH10 : (ChoirBestPrefix values i best )),
  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ False ”
.

Definition choir_singing_safety_wit_42 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (i: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (i = n)) (PreH3 : (0 <= best)) (PreH4 : (best <= n)) (PreH5 : (ChoirMinimumRemovals values (n - best ) )),
  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_full ( &( "increasing" ) ) 100 )
  **  (IntArray.undef_full ( &( "decreasing" ) ) 100 )
|--
  “ False ”
.

Definition choir_singing_safety_wit_43 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= best)) (PreH7 : (best <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirDPRightSuffix values right_values 0 )) (PreH10 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((((Znth i left_values 0) + (Znth i right_values 0) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i left_values 0) + (Znth i right_values 0) ) - 1 )) ”
) \/
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= best)) (PreH7 : (best <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirDPRightSuffix values right_values 0 )) (PreH10 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((((Znth i left_values 0) + (Znth i right_values 0) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i left_values 0) + (Znth i right_values 0) ) - 1 )) ”
).

Definition choir_singing_safety_wit_43_split_goal_1 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= best)) (PreH7 : (best <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirDPRightSuffix values right_values 0 )) (PreH10 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((((Znth i left_values 0) + (Znth i right_values 0) ) - 1 ) <= INT_MAX) ”
.

Definition choir_singing_safety_wit_43_split_goal_2 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= best)) (PreH7 : (best <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirDPRightSuffix values right_values 0 )) (PreH10 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((INT_MIN) <= (((Znth i left_values 0) + (Znth i right_values 0) ) - 1 )) ”
.

Definition choir_singing_safety_wit_44 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= best)) (PreH7 : (best <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirDPRightSuffix values right_values 0 )) (PreH10 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth i left_values 0) + (Znth i right_values 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i left_values 0) + (Znth i right_values 0) )) ”
) \/
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= best)) (PreH7 : (best <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirDPRightSuffix values right_values 0 )) (PreH10 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth i left_values 0) + (Znth i right_values 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i left_values 0) + (Znth i right_values 0) )) ”
).

Definition choir_singing_safety_wit_44_split_goal_1 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= best)) (PreH7 : (best <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirDPRightSuffix values right_values 0 )) (PreH10 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth i left_values 0) + (Znth i right_values 0) ) <= INT_MAX) ”
.

Definition choir_singing_safety_wit_44_split_goal_2 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= best)) (PreH7 : (best <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirDPRightSuffix values right_values 0 )) (PreH10 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((INT_MIN) <= ((Znth i left_values 0) + (Znth i right_values 0) )) ”
.

Definition choir_singing_safety_wit_45 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= best)) (PreH7 : (best <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirDPRightSuffix values right_values 0 )) (PreH10 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_46 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((Znth i left_values 0) + (Znth i right_values 0) ) - 1 ) > best)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= best)) (PreH8 : (best <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirDPRightSuffix values right_values 0 )) (PreH11 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> (((Znth i left_values 0) + (Znth i right_values 0) ) - 1 ))
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition choir_singing_safety_wit_47 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((Znth i left_values 0) + (Znth i right_values 0) ) - 1 ) > best)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= best)) (PreH8 : (best <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirDPRightSuffix values right_values 0 )) (PreH11 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> (((Znth i left_values 0) + (Znth i right_values 0) ) - 1 ))
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_48 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((Znth i left_values 0) + (Znth i right_values 0) ) - 1 ) <= best)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= best)) (PreH8 : (best <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirDPRightSuffix values right_values 0 )) (PreH11 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition choir_singing_safety_wit_49 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((Znth i left_values 0) + (Znth i right_values 0) ) - 1 ) <= best)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= best)) (PreH8 : (best <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirDPRightSuffix values right_values 0 )) (PreH11 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition choir_singing_safety_wit_50 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (i: Z) (best: Z)  (PreH1 : (i >= n)) (PreH2 : (i = n)) (PreH3 : (0 <= best)) (PreH4 : (best <= n)) (PreH5 : (ChoirMinimumRemovals values (n - best ) )),
  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full heights n values )
  **  (IntArray.undef_full ( &( "increasing" ) ) 100 )
  **  (IntArray.undef_full ( &( "decreasing" ) ) 100 )
|--
  “ ((n - best ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - best )) ”
.

Definition choir_singing_entail_wit_1 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (130)) values )) (PreH4 : ((@Forall Z) (Z.ge (230)) values )),
  (IntArray.undef_full ( &( "decreasing" ) ) 100 )
  **  (IntArray.undef_full ( &( "increasing" ) ) 100 )
  **  (IntArray.full heights n values )
|--
  EX (left_written: (@list Z))  (right_written: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) left_written ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_written ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.seg ( &( "increasing" ) ) 0 0 left_written )
  **  (IntArray.undef_seg ( &( "increasing" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.seg ( &( "decreasing" ) ) 0 0 right_written )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
) \/
(
forall (values: (@list Z)) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (130)) values )) (PreH4 : ((@Forall Z) (Z.ge (230)) values )),
  (IntArray.undef_full ( &( "decreasing" ) ) 100 )
  **  (IntArray.undef_full ( &( "increasing" ) ) 100 )
|--
  “ ((@Forall Z) ((@eq Z) (1)) (@nil Z) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) (@nil Z) ) ”
  &&  (IntArray.undef_seg ( &( "increasing" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
).

Definition choir_singing_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (130)) values )) (PreH4 : ((@Forall Z) (Z.ge (230)) values )),
  (IntArray.undef_full ( &( "decreasing" ) ) 100 )
  **  (IntArray.undef_full ( &( "increasing" ) ) 100 )
|--
  “ ((@Forall Z) ((@eq Z) (1)) (@nil Z) ) ”
.

Definition choir_singing_entail_wit_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (130)) values )) (PreH4 : ((@Forall Z) (Z.ge (230)) values )),
  (IntArray.undef_full ( &( "decreasing" ) ) 100 )
  **  (IntArray.undef_full ( &( "increasing" ) ) 100 )
|--
  “ ((@Forall Z) ((@eq Z) (1)) (@nil Z) ) ”
.

Definition choir_singing_entail_wit_1_split_goal_spatial :=
forall (values: (@list Z)) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (130)) values )) (PreH4 : ((@Forall Z) (Z.ge (230)) values )),
  (IntArray.undef_full ( &( "decreasing" ) ) 100 )
  **  (IntArray.undef_full ( &( "increasing" ) ) 100 )
|--
  (IntArray.undef_seg ( &( "increasing" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_entail_wit_2 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (IntArray.seg ( &( "decreasing" ) ) 0 (i + 1 ) ((@app Z) (right_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) (i + 1 ) n )
  **  (IntArray.seg ( &( "increasing" ) ) 0 (i + 1 ) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "increasing" ) ) (i + 1 ) n )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  EX (left_written_2: (@list Z))  (right_written_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) left_written_2 ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_written_2 ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.seg ( &( "increasing" ) ) 0 (i + 1 ) left_written_2 )
  **  (IntArray.undef_seg ( &( "increasing" ) ) (i + 1 ) n )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.seg ( &( "decreasing" ) ) 0 (i + 1 ) right_written_2 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) (i + 1 ) n )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
) \/
(
forall (n: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  TT && emp 
|--
  “ ((@Forall Z) ((@eq Z) (1)) ((@app Z) (right_written) (((@cons Z) (1) ((@nil Z))))) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_2_split_goal_1 :=
forall (n: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  ((@Forall Z) ((@eq Z) (1)) ((@app Z) (right_written) (((@cons Z) (1) ((@nil Z))))) )
.

Definition choir_singing_entail_wit_2_split_goal_2 :=
forall (n: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  ((@Forall Z) ((@eq Z) (1)) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) )
.

Definition choir_singing_entail_wit_3 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (IntArray.full heights n values )
  **  (IntArray.seg ( &( "increasing" ) ) 0 i left_written )
  **  (IntArray.undef_seg ( &( "increasing" ) ) i n )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.seg ( &( "decreasing" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) i n )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  EX (left_values: (@list Z))  (right_values: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values 0 ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
) \/
(
forall (values: (@list Z)) (n: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  TT && emp 
|--
  “ (ChoirDPLeftPrefix values left_written 0 ) ”
  &&  emp
).

Definition choir_singing_entail_wit_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (ChoirDPLeftPrefix values left_written 0 )
.

Definition choir_singing_entail_wit_4 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values i )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < i) ”
  &&  “ (ChoirLeftInnerProgress values left_values_2 i ((i - 1 ) + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values_2 ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values_2 )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values_2 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
) \/
(
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values i )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  TT && emp 
|--
  “ (ChoirLeftInnerProgress values left_values i ((i - 1 ) + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_4_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values i )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (ChoirLeftInnerProgress values left_values i ((i - 1 ) + 1 ) )
.

Definition choir_singing_entail_wit_5_1 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n ((@replace_Znth Z) (i) (((Znth j left_values 0) + 1 )) (left_values)) )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < i) ”
  &&  “ (ChoirLeftInnerProgress values left_values_2 i ((j - 1 ) + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values_2 ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values_2 )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values_2 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
) \/
(
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  TT && emp 
|--
  “ (ChoirLeftInnerProgress values ((@replace_Znth Z) (i) (((Znth j left_values 0) + 1 )) (left_values)) i ((j - 1 ) + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_5_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (ChoirLeftInnerProgress values ((@replace_Znth Z) (i) (((Znth j left_values 0) + 1 )) (left_values)) i ((j - 1 ) + 1 ) )
.

Definition choir_singing_entail_wit_5_2 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) >= (Znth i values 0))) (PreH2 : (j >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < i) ”
  &&  “ (ChoirLeftInnerProgress values left_values_2 i ((j - 1 ) + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values_2 ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values_2 )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values_2 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
) \/
(
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) >= (Znth i values 0))) (PreH2 : (j >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  TT && emp 
|--
  “ (ChoirLeftInnerProgress values left_values i ((j - 1 ) + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_5_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) >= (Znth i values 0))) (PreH2 : (j >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (ChoirLeftInnerProgress values left_values i ((j - 1 ) + 1 ) )
.

Definition choir_singing_entail_wit_5_3 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) <= (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < i) ”
  &&  “ (ChoirLeftInnerProgress values left_values_2 i ((j - 1 ) + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values_2 ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values_2 )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values_2 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
) \/
(
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) <= (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  TT && emp 
|--
  “ (ChoirLeftInnerProgress values left_values i ((j - 1 ) + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_5_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) <= (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (ChoirLeftInnerProgress values left_values i ((j - 1 ) + 1 ) )
.

Definition choir_singing_entail_wit_6 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((-1) <= j)) (PreH7 : (j < i)) (PreH8 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH9 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values_2 (i + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values_2 ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values_2 )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values_2 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
) \/
(
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((-1) <= j)) (PreH7 : (j < i)) (PreH8 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH9 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  TT && emp 
|--
  “ (ChoirDPLeftPrefix values left_values (i + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_6_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((-1) <= j)) (PreH7 : (j < i)) (PreH8 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH9 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (ChoirDPLeftPrefix values left_values (i + 1 ) )
.

Definition choir_singing_entail_wit_7 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values i )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= ((n - 1 ) + 1 )) ”
  &&  “ (((n - 1 ) + 1 ) <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values_2 n ) ”
  &&  “ (ChoirDPRightSuffix values right_values_2 ((n - 1 ) + 1 ) ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values_2 )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values_2 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
) \/
(
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values i )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  TT && emp 
|--
  “ (ChoirDPRightSuffix values right_values ((n - 1 ) + 1 ) ) ”
  &&  “ (ChoirDPLeftPrefix values left_values n ) ”
  &&  emp
).

Definition choir_singing_entail_wit_7_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values i )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (ChoirDPRightSuffix values right_values ((n - 1 ) + 1 ) )
.

Definition choir_singing_entail_wit_7_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values i )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (ChoirDPLeftPrefix values left_values n )
.

Definition choir_singing_entail_wit_8 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values n )) (PreH7 : (ChoirDPRightSuffix values right_values (i + 1 ) )),
  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values_2 n ) ”
  &&  “ (ChoirRightInnerProgress values right_values_2 i (i + 1 ) ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values_2 )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values_2 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
) \/
(
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values n )) (PreH7 : (ChoirDPRightSuffix values right_values (i + 1 ) )),
  TT && emp 
|--
  “ (ChoirRightInnerProgress values right_values i (i + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_8_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values n )) (PreH7 : (ChoirDPRightSuffix values right_values (i + 1 ) )),
  (ChoirRightInnerProgress values right_values i (i + 1 ) )
.

Definition choir_singing_entail_wit_9_1 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n ((@replace_Znth Z) (i) (((Znth j right_values 0) + 1 )) (right_values)) )
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values_2 n ) ”
  &&  “ (ChoirRightInnerProgress values right_values_2 i (j + 1 ) ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values_2 )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values_2 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
) \/
(
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  TT && emp 
|--
  “ (ChoirRightInnerProgress values ((@replace_Znth Z) (i) (((Znth j right_values 0) + 1 )) (right_values)) i (j + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_9_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  (ChoirRightInnerProgress values ((@replace_Znth Z) (i) (((Znth j right_values 0) + 1 )) (right_values)) i (j + 1 ) )
.

Definition choir_singing_entail_wit_9_2 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) >= (Znth i values 0))) (PreH2 : (j < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values_2 n ) ”
  &&  “ (ChoirRightInnerProgress values right_values_2 i (j + 1 ) ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values_2 )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values_2 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
) \/
(
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) >= (Znth i values 0))) (PreH2 : (j < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirRightInnerProgress values right_values i j )),
  TT && emp 
|--
  “ (ChoirRightInnerProgress values right_values i (j + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_9_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) >= (Znth i values 0))) (PreH2 : (j < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirRightInnerProgress values right_values i j )),
  (ChoirRightInnerProgress values right_values i (j + 1 ) )
.

Definition choir_singing_entail_wit_9_3 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) <= (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values_2 n ) ”
  &&  “ (ChoirRightInnerProgress values right_values_2 i (j + 1 ) ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values_2 )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values_2 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
) \/
(
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) <= (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  TT && emp 
|--
  “ (ChoirRightInnerProgress values right_values i (j + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_9_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) <= (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  (ChoirRightInnerProgress values right_values i (j + 1 ) )
.

Definition choir_singing_entail_wit_10 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= ((i - 1 ) + 1 )) ”
  &&  “ (((i - 1 ) + 1 ) <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values_2 n ) ”
  &&  “ (ChoirDPRightSuffix values right_values_2 ((i - 1 ) + 1 ) ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values_2 )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values_2 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
) \/
(
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirRightInnerProgress values right_values i j )),
  TT && emp 
|--
  “ (ChoirDPRightSuffix values right_values ((i - 1 ) + 1 ) ) ”
  &&  emp
).

Definition choir_singing_entail_wit_10_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirRightInnerProgress values right_values i j )),
  (ChoirDPRightSuffix values right_values ((i - 1 ) + 1 ) )
.

Definition choir_singing_entail_wit_11 :=
(
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values n )) (PreH7 : (ChoirDPRightSuffix values right_values (i + 1 ) )),
  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values_2 n ) ”
  &&  “ (ChoirDPRightSuffix values right_values_2 0 ) ”
  &&  “ (ChoirBestPrefix values 0 0 ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values_2 )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values_2 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
) \/
(
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values n )) (PreH7 : (ChoirDPRightSuffix values right_values (i + 1 ) )),
  TT && emp 
|--
  “ (ChoirBestPrefix values 0 0 ) ”
  &&  “ (ChoirDPRightSuffix values right_values 0 ) ”
  &&  emp
).

Definition choir_singing_entail_wit_11_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values n )) (PreH7 : (ChoirDPRightSuffix values right_values (i + 1 ) )),
  (ChoirBestPrefix values 0 0 )
.

Definition choir_singing_entail_wit_11_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= (i + 1 ))) (PreH5 : ((i + 1 ) <= n)) (PreH6 : (ChoirDPLeftPrefix values left_values n )) (PreH7 : (ChoirDPRightSuffix values right_values (i + 1 ) )),
  (ChoirDPRightSuffix values right_values 0 )
.

Definition choir_singing_entail_wit_12_1 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((Znth i left_values 0) + (Znth i right_values 0) ) - 1 ) > best)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= best)) (PreH8 : (best <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirDPRightSuffix values right_values 0 )) (PreH11 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  (EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= (((Znth i left_values 0) + (Znth i right_values 0) ) - 1 )) ”
  &&  “ ((((Znth i left_values 0) + (Znth i right_values 0) ) - 1 ) <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values_2 n ) ”
  &&  “ (ChoirDPRightSuffix values right_values_2 0 ) ”
  &&  “ (ChoirBestPrefix values (i + 1 ) (((Znth i left_values 0) + (Znth i right_values 0) ) - 1 ) ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values_2 )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values_2 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 ))
  ||
  (“ ((i + 1 ) = n) ”
  &&  “ (0 <= (((Znth i left_values 0) + (Znth i right_values 0) ) - 1 )) ”
  &&  “ ((((Znth i left_values 0) + (Znth i right_values 0) ) - 1 ) <= n) ”
  &&  “ (ChoirMinimumRemovals values (n - (((Znth i left_values 0) + (Znth i right_values 0) ) - 1 ) ) ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.undef_full ( &( "increasing" ) ) 100 )
  **  (IntArray.undef_full ( &( "decreasing" ) ) 100 ))
.

Definition choir_singing_entail_wit_12_2 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : ((((Znth i left_values 0) + (Znth i right_values 0) ) - 1 ) <= best)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= best)) (PreH8 : (best <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirDPRightSuffix values right_values 0 )) (PreH11 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  (EX (left_values_2: (@list Z))  (right_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values_2 n ) ”
  &&  “ (ChoirDPRightSuffix values right_values_2 0 ) ”
  &&  “ (ChoirBestPrefix values (i + 1 ) best ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values_2 )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values_2 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 ))
  ||
  (“ ((i + 1 ) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= n) ”
  &&  “ (ChoirMinimumRemovals values (n - best ) ) ”
  &&  (IntArray.full heights n values )
  **  (IntArray.undef_full ( &( "increasing" ) ) 100 )
  **  (IntArray.undef_full ( &( "decreasing" ) ) 100 ))
.

Definition choir_singing_return_wit_1 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (i: Z) (best: Z)  (PreH1 : (i >= n)) (PreH2 : (i = n)) (PreH3 : (0 <= best)) (PreH4 : (best <= n)) (PreH5 : (ChoirMinimumRemovals values (n - best ) )),
  (IntArray.full heights n values )
|--
  “ (ChoirMinimumRemovals values (n - best ) ) ”
  &&  (IntArray.full heights n values )
.

Definition choir_singing_partial_solve_wit_1 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (IntArray.full heights n values )
  **  (IntArray.seg ( &( "increasing" ) ) 0 i left_written )
  **  (IntArray.undef_seg ( &( "increasing" ) ) i n )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.seg ( &( "decreasing" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) i n )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) left_written ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_written ) ”
  &&  (((( &( "increasing" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "increasing" ) ) (i + 1 ) n )
  **  (IntArray.full heights n values )
  **  (IntArray.seg ( &( "increasing" ) ) 0 i left_written )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.seg ( &( "decreasing" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) i n )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_partial_solve_wit_2 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_written: (@list Z)) (right_written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : ((@Forall Z) ((@eq Z) (1)) left_written )) (PreH7 : ((@Forall Z) ((@eq Z) (1)) right_written )),
  (IntArray.seg ( &( "increasing" ) ) 0 (i + 1 ) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "increasing" ) ) (i + 1 ) n )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.seg ( &( "decreasing" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) i n )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) left_written ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_written ) ”
  &&  (((( &( "decreasing" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "decreasing" ) ) (i + 1 ) n )
  **  (IntArray.seg ( &( "increasing" ) ) 0 (i + 1 ) ((@app Z) (left_written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "increasing" ) ) (i + 1 ) n )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.seg ( &( "decreasing" ) ) 0 i right_written )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_partial_solve_wit_3 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((-1) <= j)) (PreH7 : (j < i)) (PreH8 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH9 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (j >= 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < i) ”
  &&  “ (ChoirLeftInnerProgress values left_values i (j + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values ) ”
  &&  (((heights + (j * sizeof(INT)))) # Int  |-> (Znth j values 0))
  **  (IntArray.missing_i heights j 0 n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_partial_solve_wit_4 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((-1) <= j)) (PreH7 : (j < i)) (PreH8 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH9 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (j >= 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < i) ”
  &&  “ (ChoirLeftInnerProgress values left_values i (j + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values ) ”
  &&  (((heights + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i heights i 0 n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_partial_solve_wit_5 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) < (Znth i values 0))) (PreH2 : (j >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((Znth j values 0) < (Znth i values 0)) ”
  &&  “ (j >= 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < i) ”
  &&  “ (ChoirLeftInnerProgress values left_values i (j + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values ) ”
  &&  (((( &( "increasing" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth j left_values 0))
  **  (IntArray.missing_i ( &( "increasing" ) ) j 0 n left_values )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_partial_solve_wit_6 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) < (Znth i values 0))) (PreH2 : (j >= 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH10 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((Znth j values 0) < (Znth i values 0)) ”
  &&  “ (j >= 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < i) ”
  &&  “ (ChoirLeftInnerProgress values left_values i (j + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values ) ”
  &&  (((( &( "increasing" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i left_values 0))
  **  (IntArray.missing_i ( &( "increasing" ) ) i 0 n left_values )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_partial_solve_wit_7 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j left_values 0) + 1 ) > (Znth i left_values 0)) ”
  &&  “ ((Znth j values 0) < (Znth i values 0)) ”
  &&  “ (j >= 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < i) ”
  &&  “ (ChoirLeftInnerProgress values left_values i (j + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values ) ”
  &&  (((( &( "increasing" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth j left_values 0))
  **  (IntArray.missing_i ( &( "increasing" ) ) j 0 n left_values )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_partial_solve_wit_8 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j left_values 0) + 1 ) > (Znth i left_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j >= 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress values left_values i (j + 1 ) )) (PreH11 : ((@Forall Z) ((@eq Z) (1)) right_values )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j left_values 0) + 1 ) > (Znth i left_values 0)) ”
  &&  “ ((Znth j values 0) < (Znth i values 0)) ”
  &&  “ (j >= 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < i) ”
  &&  “ (ChoirLeftInnerProgress values left_values i (j + 1 ) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (1)) right_values ) ”
  &&  (((( &( "increasing" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "increasing" ) ) i 0 n left_values )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_partial_solve_wit_9 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (j < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values n ) ”
  &&  “ (ChoirRightInnerProgress values right_values i j ) ”
  &&  (((heights + (j * sizeof(INT)))) # Int  |-> (Znth j values 0))
  **  (IntArray.missing_i heights j 0 n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_partial_solve_wit_10 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (j < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values n ) ”
  &&  “ (ChoirRightInnerProgress values right_values i j ) ”
  &&  (((heights + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i heights i 0 n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_partial_solve_wit_11 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) < (Znth i values 0))) (PreH2 : (j < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((Znth j values 0) < (Znth i values 0)) ”
  &&  “ (j < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values n ) ”
  &&  “ (ChoirRightInnerProgress values right_values i j ) ”
  &&  (((( &( "decreasing" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth j right_values 0))
  **  (IntArray.missing_i ( &( "decreasing" ) ) j 0 n right_values )
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_partial_solve_wit_12 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j values 0) < (Znth i values 0))) (PreH2 : (j < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (ChoirDPLeftPrefix values left_values n )) (PreH10 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ ((Znth j values 0) < (Znth i values 0)) ”
  &&  “ (j < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values n ) ”
  &&  “ (ChoirRightInnerProgress values right_values i j ) ”
  &&  (((( &( "decreasing" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i right_values 0))
  **  (IntArray.missing_i ( &( "decreasing" ) ) i 0 n right_values )
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_partial_solve_wit_13 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j right_values 0) + 1 ) > (Znth i right_values 0)) ”
  &&  “ ((Znth j values 0) < (Znth i values 0)) ”
  &&  “ (j < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values n ) ”
  &&  “ (ChoirRightInnerProgress values right_values i j ) ”
  &&  (((( &( "decreasing" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth j right_values 0))
  **  (IntArray.missing_i ( &( "decreasing" ) ) j 0 n right_values )
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_partial_solve_wit_14 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((Znth j right_values 0) + 1 ) > (Znth i right_values 0))) (PreH2 : ((Znth j values 0) < (Znth i values 0))) (PreH3 : (j < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (ChoirDPLeftPrefix values left_values n )) (PreH11 : (ChoirRightInnerProgress values right_values i j )),
  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (((Znth j right_values 0) + 1 ) > (Znth i right_values 0)) ”
  &&  “ ((Znth j values 0) < (Znth i values 0)) ”
  &&  “ (j < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values n ) ”
  &&  “ (ChoirRightInnerProgress values right_values i j ) ”
  &&  (((( &( "decreasing" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "decreasing" ) ) i 0 n right_values )
  **  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_partial_solve_wit_15 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= best)) (PreH7 : (best <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirDPRightSuffix values right_values 0 )) (PreH10 : (ChoirBestPrefix values i best )),
  (IntArray.full heights n values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values n ) ”
  &&  “ (ChoirDPRightSuffix values right_values 0 ) ”
  &&  “ (ChoirBestPrefix values i best ) ”
  &&  (((( &( "increasing" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i left_values 0))
  **  (IntArray.missing_i ( &( "increasing" ) ) i 0 n left_values )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Definition choir_singing_partial_solve_wit_16 :=
forall (values: (@list Z)) (heights: Z) (n: Z) (left_values: (@list Z)) (right_values: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= best)) (PreH7 : (best <= n)) (PreH8 : (ChoirDPLeftPrefix values left_values n )) (PreH9 : (ChoirDPRightSuffix values right_values 0 )) (PreH10 : (ChoirBestPrefix values i best )),
  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.full ( &( "decreasing" ) ) n right_values )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= n) ”
  &&  “ (ChoirDPLeftPrefix values left_values n ) ”
  &&  “ (ChoirDPRightSuffix values right_values 0 ) ”
  &&  “ (ChoirBestPrefix values i best ) ”
  &&  (((( &( "decreasing" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i right_values 0))
  **  (IntArray.missing_i ( &( "decreasing" ) ) i 0 n right_values )
  **  (IntArray.full ( &( "increasing" ) ) n left_values )
  **  (IntArray.full heights n values )
  **  (IntArray.undef_seg ( &( "increasing" ) ) n 100 )
  **  (IntArray.undef_seg ( &( "decreasing" ) ) n 100 )
.

Module Type VC_Correct.


Axiom proof_of_choir_singing_safety_wit_1 : choir_singing_safety_wit_1.
Axiom proof_of_choir_singing_safety_wit_2 : choir_singing_safety_wit_2.
Axiom proof_of_choir_singing_safety_wit_3 : choir_singing_safety_wit_3.
Axiom proof_of_choir_singing_safety_wit_4 : choir_singing_safety_wit_4.
Axiom proof_of_choir_singing_safety_wit_5 : choir_singing_safety_wit_5.
Axiom proof_of_choir_singing_safety_wit_6 : choir_singing_safety_wit_6.
Axiom proof_of_choir_singing_safety_wit_7 : choir_singing_safety_wit_7.
Axiom proof_of_choir_singing_safety_wit_8 : choir_singing_safety_wit_8.
Axiom proof_of_choir_singing_safety_wit_9 : choir_singing_safety_wit_9.
Axiom proof_of_choir_singing_safety_wit_10 : choir_singing_safety_wit_10.
Axiom proof_of_choir_singing_safety_wit_11 : choir_singing_safety_wit_11.
Axiom proof_of_choir_singing_safety_wit_12 : choir_singing_safety_wit_12.
Axiom proof_of_choir_singing_safety_wit_13 : choir_singing_safety_wit_13.
Axiom proof_of_choir_singing_safety_wit_14 : choir_singing_safety_wit_14.
Axiom proof_of_choir_singing_safety_wit_15 : choir_singing_safety_wit_15.
Axiom proof_of_choir_singing_safety_wit_16 : choir_singing_safety_wit_16.
Axiom proof_of_choir_singing_safety_wit_17 : choir_singing_safety_wit_17.
Axiom proof_of_choir_singing_safety_wit_18 : choir_singing_safety_wit_18.
Axiom proof_of_choir_singing_safety_wit_19 : choir_singing_safety_wit_19.
Axiom proof_of_choir_singing_safety_wit_20 : choir_singing_safety_wit_20.
Axiom proof_of_choir_singing_safety_wit_21 : choir_singing_safety_wit_21.
Axiom proof_of_choir_singing_safety_wit_22 : choir_singing_safety_wit_22.
Axiom proof_of_choir_singing_safety_wit_23 : choir_singing_safety_wit_23.
Axiom proof_of_choir_singing_safety_wit_24 : choir_singing_safety_wit_24.
Axiom proof_of_choir_singing_safety_wit_25 : choir_singing_safety_wit_25.
Axiom proof_of_choir_singing_safety_wit_26 : choir_singing_safety_wit_26.
Axiom proof_of_choir_singing_safety_wit_27 : choir_singing_safety_wit_27.
Axiom proof_of_choir_singing_safety_wit_28 : choir_singing_safety_wit_28.
Axiom proof_of_choir_singing_safety_wit_29 : choir_singing_safety_wit_29.
Axiom proof_of_choir_singing_safety_wit_30 : choir_singing_safety_wit_30.
Axiom proof_of_choir_singing_safety_wit_31 : choir_singing_safety_wit_31.
Axiom proof_of_choir_singing_safety_wit_32 : choir_singing_safety_wit_32.
Axiom proof_of_choir_singing_safety_wit_33 : choir_singing_safety_wit_33.
Axiom proof_of_choir_singing_safety_wit_34 : choir_singing_safety_wit_34.
Axiom proof_of_choir_singing_safety_wit_35 : choir_singing_safety_wit_35.
Axiom proof_of_choir_singing_safety_wit_36 : choir_singing_safety_wit_36.
Axiom proof_of_choir_singing_safety_wit_37 : choir_singing_safety_wit_37.
Axiom proof_of_choir_singing_safety_wit_38 : choir_singing_safety_wit_38.
Axiom proof_of_choir_singing_safety_wit_39 : choir_singing_safety_wit_39.
Axiom proof_of_choir_singing_safety_wit_40 : choir_singing_safety_wit_40.
Axiom proof_of_choir_singing_safety_wit_41 : choir_singing_safety_wit_41.
Axiom proof_of_choir_singing_safety_wit_42 : choir_singing_safety_wit_42.
Axiom proof_of_choir_singing_safety_wit_43 : choir_singing_safety_wit_43.
Axiom proof_of_choir_singing_safety_wit_44 : choir_singing_safety_wit_44.
Axiom proof_of_choir_singing_safety_wit_45 : choir_singing_safety_wit_45.
Axiom proof_of_choir_singing_safety_wit_46 : choir_singing_safety_wit_46.
Axiom proof_of_choir_singing_safety_wit_47 : choir_singing_safety_wit_47.
Axiom proof_of_choir_singing_safety_wit_48 : choir_singing_safety_wit_48.
Axiom proof_of_choir_singing_safety_wit_49 : choir_singing_safety_wit_49.
Axiom proof_of_choir_singing_safety_wit_50 : choir_singing_safety_wit_50.
Axiom proof_of_choir_singing_entail_wit_1 : choir_singing_entail_wit_1.
Axiom proof_of_choir_singing_entail_wit_2 : choir_singing_entail_wit_2.
Axiom proof_of_choir_singing_entail_wit_3 : choir_singing_entail_wit_3.
Axiom proof_of_choir_singing_entail_wit_4 : choir_singing_entail_wit_4.
Axiom proof_of_choir_singing_entail_wit_5_1 : choir_singing_entail_wit_5_1.
Axiom proof_of_choir_singing_entail_wit_5_2 : choir_singing_entail_wit_5_2.
Axiom proof_of_choir_singing_entail_wit_5_3 : choir_singing_entail_wit_5_3.
Axiom proof_of_choir_singing_entail_wit_6 : choir_singing_entail_wit_6.
Axiom proof_of_choir_singing_entail_wit_7 : choir_singing_entail_wit_7.
Axiom proof_of_choir_singing_entail_wit_8 : choir_singing_entail_wit_8.
Axiom proof_of_choir_singing_entail_wit_9_1 : choir_singing_entail_wit_9_1.
Axiom proof_of_choir_singing_entail_wit_9_2 : choir_singing_entail_wit_9_2.
Axiom proof_of_choir_singing_entail_wit_9_3 : choir_singing_entail_wit_9_3.
Axiom proof_of_choir_singing_entail_wit_10 : choir_singing_entail_wit_10.
Axiom proof_of_choir_singing_entail_wit_11 : choir_singing_entail_wit_11.
Axiom proof_of_choir_singing_entail_wit_12_1 : choir_singing_entail_wit_12_1.
Axiom proof_of_choir_singing_entail_wit_12_2 : choir_singing_entail_wit_12_2.
Axiom proof_of_choir_singing_return_wit_1 : choir_singing_return_wit_1.
Axiom proof_of_choir_singing_partial_solve_wit_1 : choir_singing_partial_solve_wit_1.
Axiom proof_of_choir_singing_partial_solve_wit_2 : choir_singing_partial_solve_wit_2.
Axiom proof_of_choir_singing_partial_solve_wit_3 : choir_singing_partial_solve_wit_3.
Axiom proof_of_choir_singing_partial_solve_wit_4 : choir_singing_partial_solve_wit_4.
Axiom proof_of_choir_singing_partial_solve_wit_5 : choir_singing_partial_solve_wit_5.
Axiom proof_of_choir_singing_partial_solve_wit_6 : choir_singing_partial_solve_wit_6.
Axiom proof_of_choir_singing_partial_solve_wit_7 : choir_singing_partial_solve_wit_7.
Axiom proof_of_choir_singing_partial_solve_wit_8 : choir_singing_partial_solve_wit_8.
Axiom proof_of_choir_singing_partial_solve_wit_9 : choir_singing_partial_solve_wit_9.
Axiom proof_of_choir_singing_partial_solve_wit_10 : choir_singing_partial_solve_wit_10.
Axiom proof_of_choir_singing_partial_solve_wit_11 : choir_singing_partial_solve_wit_11.
Axiom proof_of_choir_singing_partial_solve_wit_12 : choir_singing_partial_solve_wit_12.
Axiom proof_of_choir_singing_partial_solve_wit_13 : choir_singing_partial_solve_wit_13.
Axiom proof_of_choir_singing_partial_solve_wit_14 : choir_singing_partial_solve_wit_14.
Axiom proof_of_choir_singing_partial_solve_wit_15 : choir_singing_partial_solve_wit_15.
Axiom proof_of_choir_singing_partial_solve_wit_16 : choir_singing_partial_solve_wit_16.

End VC_Correct.
