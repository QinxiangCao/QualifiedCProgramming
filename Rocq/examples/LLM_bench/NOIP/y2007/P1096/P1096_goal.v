From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1096 Require Import P1096_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1096 Require Import P1096_c_program_spec.
Import P1096_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1096.P1096_lib.
Local Open Scope sac_scope.

(*----- Function count_double_hanoi_moves -----*)

Definition count_double_hanoi_moves_safety_wit_1 :=
forall (n: Z) (digits: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200)),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray.undef_full digits 61 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_double_hanoi_moves_safety_wit_2 :=
forall (n: Z) (digits: Z) (prefix: (@list Z)) (position: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200)) (PreH3 : (0 <= position)) (PreH4 : (position <= 61)) (PreH5 : ((HanoiDecimalValue (prefix)) = 0)) (PreH6 : ((@Forall Z) (Z.le (0)) prefix )) (PreH7 : ((@Forall Z) (Z.gt (10)) prefix )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.seg digits 0 position prefix )
  **  (IntArray.undef_seg digits position 61 )
|--
  “ (61 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 61) ”
.

Definition count_double_hanoi_moves_safety_wit_3 :=
forall (n: Z) (digits: Z) (prefix: (@list Z)) (position: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= position)) (PreH5 : (position <= 61)) (PreH6 : ((HanoiDecimalValue (prefix)) = 0)) (PreH7 : ((@Forall Z) (Z.le (0)) prefix )) (PreH8 : ((@Forall Z) (Z.gt (10)) prefix )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.seg digits 0 position prefix )
  **  (IntArray.undef_seg digits position 61 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_double_hanoi_moves_safety_wit_4 :=
forall (n: Z) (digits: Z) (prefix: (@list Z)) (position: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= position)) (PreH5 : (position <= 61)) (PreH6 : ((HanoiDecimalValue (prefix)) = 0)) (PreH7 : ((@Forall Z) (Z.le (0)) prefix )) (PreH8 : ((@Forall Z) (Z.gt (10)) prefix )),
  (IntArray.seg digits 0 (position + 1 ) ((@app Z) (prefix) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg digits (position + 1 ) 61 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "position" ) )) # Int  |-> position)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition count_double_hanoi_moves_safety_wit_5 :=
forall (n: Z) (digits: Z) (prefix: (@list Z)) (position: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= position)) (PreH5 : (position <= 61)) (PreH6 : ((HanoiDecimalValue (prefix)) = 0)) (PreH7 : ((@Forall Z) (Z.le (0)) prefix )) (PreH8 : ((@Forall Z) (Z.gt (10)) prefix )),
  (IntArray.seg digits 0 (position + 1 ) ((@app Z) (prefix) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg digits (position + 1 ) 61 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "position" ) )) # Int  |-> position)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_double_hanoi_moves_safety_wit_6 :=
forall (n: Z) (digits: Z) (prefix: (@list Z)) (position: Z)  (PreH1 : (position >= 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= position)) (PreH5 : (position <= 61)) (PreH6 : ((HanoiDecimalValue (prefix)) = 0)) (PreH7 : ((@Forall Z) (Z.le (0)) prefix )) (PreH8 : ((@Forall Z) (Z.gt (10)) prefix )),
  ((( &( "level" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray.seg digits 0 position prefix )
  **  (IntArray.undef_seg digits position 61 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_double_hanoi_moves_safety_wit_7 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z)  (PreH1 : (level < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level <= n)) (PreH6 : ((HanoiDecimalValue (data)) = ((Z.pow (2) ((level + 1 ))) - 2 ))) (PreH7 : ((@Forall Z) (Z.le (0)) data )) (PreH8 : ((@Forall Z) (Z.gt (10)) data )),
  ((( &( "carry" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.full digits 61 data )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_double_hanoi_moves_safety_wit_8 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z)  (PreH1 : (level < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level <= n)) (PreH6 : ((HanoiDecimalValue (data)) = ((Z.pow (2) ((level + 1 ))) - 2 ))) (PreH7 : ((@Forall Z) (Z.le (0)) data )) (PreH8 : ((@Forall Z) (Z.gt (10)) data )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "carry" ) )) # Int  |-> 2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.full digits 61 data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_double_hanoi_moves_safety_wit_9 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200)) (PreH3 : (0 <= level)) (PreH4 : (level < n)) (PreH5 : (0 <= position)) (PreH6 : (position <= 61)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 2)) (PreH9 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH10 : ((@Forall Z) (Z.le (0)) data )) (PreH11 : ((@Forall Z) (Z.gt (10)) data )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray.full digits 61 data )
|--
  “ (61 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 61) ”
.

Definition count_double_hanoi_moves_safety_wit_10 :=
(
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 data )
  **  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((2 * (Znth position data 0) ) + carry ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * (Znth position data 0) ) + carry )) ”
) \/
(
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 data )
  **  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((2 * (Znth position data 0) ) + carry ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * (Znth position data 0) ) + carry )) ”
).

Definition count_double_hanoi_moves_safety_wit_10_split_goal_1 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 data )
  **  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((2 * (Znth position data 0) ) + carry ) <= INT_MAX) ”
.

Definition count_double_hanoi_moves_safety_wit_10_split_goal_2 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 data )
  **  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((INT_MIN) <= ((2 * (Znth position data 0) ) + carry )) ”
.

Definition count_double_hanoi_moves_safety_wit_11 :=
(
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 data )
  **  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((2 * (Znth position data 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * (Znth position data 0) )) ”
) \/
(
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 data )
  **  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((2 * (Znth position data 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * (Znth position data 0) )) ”
).

Definition count_double_hanoi_moves_safety_wit_11_split_goal_1 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 data )
  **  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((2 * (Znth position data 0) ) <= INT_MAX) ”
.

Definition count_double_hanoi_moves_safety_wit_11_split_goal_2 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 data )
  **  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((INT_MIN) <= (2 * (Znth position data 0) )) ”
.

Definition count_double_hanoi_moves_safety_wit_12 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray.full digits 61 data )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_double_hanoi_moves_safety_wit_13 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 data )
  **  ((( &( "total" ) )) # Int  |-> ((2 * (Znth position data 0) ) + carry ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((2 * (Znth position data 0) ) + carry ) <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition count_double_hanoi_moves_safety_wit_14 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 data )
  **  ((( &( "total" ) )) # Int  |-> ((2 * (Znth position data 0) ) + carry ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition count_double_hanoi_moves_safety_wit_15 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 ((@replace_Znth Z) (position) ((((2 * (Znth position data 0) ) + carry ) % ( 10 ) )) (data)) )
  **  ((( &( "total" ) )) # Int  |-> ((2 * (Znth position data 0) ) + carry ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((2 * (Znth position data 0) ) + carry ) <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition count_double_hanoi_moves_safety_wit_16 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 ((@replace_Znth Z) (position) ((((2 * (Znth position data 0) ) + carry ) % ( 10 ) )) (data)) )
  **  ((( &( "total" ) )) # Int  |-> ((2 * (Znth position data 0) ) + carry ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition count_double_hanoi_moves_safety_wit_17 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 ((@replace_Znth Z) (position) ((((2 * (Znth position data 0) ) + carry ) % ( 10 ) )) (data)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> (((2 * (Znth position data 0) ) + carry ) ÷ 10 ))
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition count_double_hanoi_moves_safety_wit_18 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 ((@replace_Znth Z) (position) ((((2 * (Znth position data 0) ) + carry ) % ( 10 ) )) (data)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "carry" ) )) # Int  |-> (((2 * (Znth position data 0) ) + carry ) ÷ 10 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_double_hanoi_moves_safety_wit_19 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position >= 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.full digits 61 data )
|--
  “ ((level + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (level + 1 )) ”
.

Definition count_double_hanoi_moves_safety_wit_20 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position >= 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.full digits 61 data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_double_hanoi_moves_entail_wit_1 :=
(
forall (n: Z) (digits: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200)),
  (IntArray.undef_full digits 61 )
|--
  EX (prefix: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 61) ”
  &&  “ ((HanoiDecimalValue (prefix)) = 0) ”
  &&  “ ((@Forall Z) (Z.le (0)) prefix ) ”
  &&  “ ((@Forall Z) (Z.gt (10)) prefix ) ”
  &&  (IntArray.seg digits 0 0 prefix )
  **  (IntArray.undef_seg digits 0 61 )
) \/
(
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200)),
  TT && emp 
|--
  “ ((@Forall Z) (Z.gt (10)) (@nil Z) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (@nil Z) ) ”
  &&  “ ((HanoiDecimalValue ((@nil Z))) = 0) ”
  &&  emp
).

Definition count_double_hanoi_moves_entail_wit_1_split_goal_1 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200)),
  ((@Forall Z) (Z.gt (10)) (@nil Z) )
.

Definition count_double_hanoi_moves_entail_wit_1_split_goal_2 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200)),
  ((@Forall Z) (Z.le (0)) (@nil Z) )
.

Definition count_double_hanoi_moves_entail_wit_1_split_goal_3 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200)),
  ((HanoiDecimalValue ((@nil Z))) = 0)
.

Definition count_double_hanoi_moves_entail_wit_2 :=
(
forall (n: Z) (digits: Z) (prefix: (@list Z)) (position: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= position)) (PreH5 : (position <= 61)) (PreH6 : ((HanoiDecimalValue (prefix)) = 0)) (PreH7 : ((@Forall Z) (Z.le (0)) prefix )) (PreH8 : ((@Forall Z) (Z.gt (10)) prefix )),
  (IntArray.seg digits 0 (position + 1 ) ((@app Z) (prefix) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg digits (position + 1 ) 61 )
|--
  EX (prefix_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= 61) ”
  &&  “ ((HanoiDecimalValue (prefix_2)) = 0) ”
  &&  “ ((@Forall Z) (Z.le (0)) prefix_2 ) ”
  &&  “ ((@Forall Z) (Z.gt (10)) prefix_2 ) ”
  &&  (IntArray.seg digits 0 (position + 1 ) prefix_2 )
  **  (IntArray.undef_seg digits (position + 1 ) 61 )
) \/
(
forall (n: Z) (prefix: (@list Z)) (position: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= position)) (PreH5 : (position <= 61)) (PreH6 : ((HanoiDecimalValue (prefix)) = 0)) (PreH7 : ((@Forall Z) (Z.le (0)) prefix )) (PreH8 : ((@Forall Z) (Z.gt (10)) prefix )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.gt (10)) ((@app Z) (prefix) (((@cons Z) (0) ((@nil Z))))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@app Z) (prefix) (((@cons Z) (0) ((@nil Z))))) ) ”
  &&  “ ((HanoiDecimalValue (((@app Z) (prefix) (((@cons Z) (0) ((@nil Z))))))) = 0) ”
  &&  emp
).

Definition count_double_hanoi_moves_entail_wit_2_split_goal_1 :=
forall (n: Z) (prefix: (@list Z)) (position: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= position)) (PreH5 : (position <= 61)) (PreH6 : ((HanoiDecimalValue (prefix)) = 0)) (PreH7 : ((@Forall Z) (Z.le (0)) prefix )) (PreH8 : ((@Forall Z) (Z.gt (10)) prefix )),
  ((@Forall Z) (Z.gt (10)) ((@app Z) (prefix) (((@cons Z) (0) ((@nil Z))))) )
.

Definition count_double_hanoi_moves_entail_wit_2_split_goal_2 :=
forall (n: Z) (prefix: (@list Z)) (position: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= position)) (PreH5 : (position <= 61)) (PreH6 : ((HanoiDecimalValue (prefix)) = 0)) (PreH7 : ((@Forall Z) (Z.le (0)) prefix )) (PreH8 : ((@Forall Z) (Z.gt (10)) prefix )),
  ((@Forall Z) (Z.le (0)) ((@app Z) (prefix) (((@cons Z) (0) ((@nil Z))))) )
.

Definition count_double_hanoi_moves_entail_wit_2_split_goal_3 :=
forall (n: Z) (prefix: (@list Z)) (position: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= position)) (PreH5 : (position <= 61)) (PreH6 : ((HanoiDecimalValue (prefix)) = 0)) (PreH7 : ((@Forall Z) (Z.le (0)) prefix )) (PreH8 : ((@Forall Z) (Z.gt (10)) prefix )),
  ((HanoiDecimalValue (((@app Z) (prefix) (((@cons Z) (0) ((@nil Z))))))) = 0)
.

Definition count_double_hanoi_moves_entail_wit_3 :=
(
forall (n: Z) (digits: Z) (prefix: (@list Z)) (position: Z)  (PreH1 : (position >= 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= position)) (PreH5 : (position <= 61)) (PreH6 : ((HanoiDecimalValue (prefix)) = 0)) (PreH7 : ((@Forall Z) (Z.le (0)) prefix )) (PreH8 : ((@Forall Z) (Z.gt (10)) prefix )),
  (IntArray.seg digits 0 position prefix )
  **  (IntArray.undef_seg digits position 61 )
|--
  EX (data: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((HanoiDecimalValue (data)) = ((Z.pow (2) ((0 + 1 ))) - 2 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) data ) ”
  &&  “ ((@Forall Z) (Z.gt (10)) data ) ”
  &&  (IntArray.full digits 61 data )
) \/
(
forall (n: Z) (prefix: (@list Z)) (position: Z)  (PreH1 : (position >= 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= position)) (PreH5 : (position <= 61)) (PreH6 : ((HanoiDecimalValue (prefix)) = 0)) (PreH7 : ((@Forall Z) (Z.le (0)) prefix )) (PreH8 : ((@Forall Z) (Z.gt (10)) prefix )),
  TT && emp 
|--
  “ (0 = ((Z.pow (2) ((0 + 1 ))) - 2 )) ”
  &&  emp
).

Definition count_double_hanoi_moves_entail_wit_3_split_goal_1 :=
forall (n: Z) (prefix: (@list Z)) (position: Z)  (PreH1 : (position >= 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= position)) (PreH5 : (position <= 61)) (PreH6 : ((HanoiDecimalValue (prefix)) = 0)) (PreH7 : ((@Forall Z) (Z.le (0)) prefix )) (PreH8 : ((@Forall Z) (Z.gt (10)) prefix )),
  (0 = ((Z.pow (2) ((0 + 1 ))) - 2 ))
.

Definition count_double_hanoi_moves_entail_wit_4 :=
(
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z)  (PreH1 : (level < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level <= n)) (PreH6 : ((HanoiDecimalValue (data)) = ((Z.pow (2) ((level + 1 ))) - 2 ))) (PreH7 : ((@Forall Z) (Z.le (0)) data )) (PreH8 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 data )
|--
  EX (data_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (0 <= level) ”
  &&  “ (level < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 61) ”
  &&  “ (0 <= 2) ”
  &&  “ (2 <= 2) ”
  &&  “ (((HanoiDecimalValue (data_2)) + ((Z.pow (10) (0)) * (2 + (HanoiDecimalValue (((@sublist Z) (0) (61) (data_2)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) data_2 ) ”
  &&  “ ((@Forall Z) (Z.gt (10)) data_2 ) ”
  &&  (IntArray.full digits 61 data_2 )
) \/
(
forall (n: Z) (data: (@list Z)) (level: Z)  (PreH1 : (level < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level <= n)) (PreH6 : ((HanoiDecimalValue (data)) = ((Z.pow (2) ((level + 1 ))) - 2 ))) (PreH7 : ((@Forall Z) (Z.le (0)) data )) (PreH8 : ((@Forall Z) (Z.gt (10)) data )),
  TT && emp 
|--
  “ (((HanoiDecimalValue (data)) + ((Z.pow (10) (0)) * (2 + (HanoiDecimalValue (((@sublist Z) (0) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 )) ”
  &&  emp
).

Definition count_double_hanoi_moves_entail_wit_4_split_goal_1 :=
forall (n: Z) (data: (@list Z)) (level: Z)  (PreH1 : (level < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level <= n)) (PreH6 : ((HanoiDecimalValue (data)) = ((Z.pow (2) ((level + 1 ))) - 2 ))) (PreH7 : ((@Forall Z) (Z.le (0)) data )) (PreH8 : ((@Forall Z) (Z.gt (10)) data )),
  (((HanoiDecimalValue (data)) + ((Z.pow (10) (0)) * (2 + (HanoiDecimalValue (((@sublist Z) (0) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))
.

Definition count_double_hanoi_moves_entail_wit_5 :=
(
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 ((@replace_Znth Z) (position) ((((2 * (Znth position data 0) ) + carry ) % ( 10 ) )) (data)) )
|--
  EX (data_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (0 <= level) ”
  &&  “ (level < n) ”
  &&  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= 61) ”
  &&  “ (0 <= (((2 * (Znth position data 0) ) + carry ) ÷ 10 )) ”
  &&  “ ((((2 * (Znth position data 0) ) + carry ) ÷ 10 ) <= 2) ”
  &&  “ (((HanoiDecimalValue (data_2)) + ((Z.pow (10) ((position + 1 ))) * ((((2 * (Znth position data 0) ) + carry ) ÷ 10 ) + (HanoiDecimalValue (((@sublist Z) ((position + 1 )) (61) (data_2)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) data_2 ) ”
  &&  “ ((@Forall Z) (Z.gt (10)) data_2 ) ”
  &&  (IntArray.full digits 61 data_2 )
) \/
(
forall (n: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.gt (10)) ((@replace_Znth Z) (position) ((((2 * (Znth position data 0) ) + carry ) % ( 10 ) )) (data)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (position) ((((2 * (Znth position data 0) ) + carry ) % ( 10 ) )) (data)) ) ”
  &&  “ (((HanoiDecimalValue (((@replace_Znth Z) (position) ((((2 * (Znth position data 0) ) + carry ) % ( 10 ) )) (data)))) + ((Z.pow (10) ((position + 1 ))) * ((((2 * (Znth position data 0) ) + carry ) ÷ 10 ) + (HanoiDecimalValue (((@sublist Z) ((position + 1 )) (61) (((@replace_Znth Z) (position) ((((2 * (Znth position data 0) ) + carry ) % ( 10 ) )) (data)))))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 )) ”
  &&  “ ((((2 * (Znth position data 0) ) + carry ) ÷ 10 ) <= 2) ”
  &&  “ (0 <= (((2 * (Znth position data 0) ) + carry ) ÷ 10 )) ”
  &&  emp
).

Definition count_double_hanoi_moves_entail_wit_5_split_goal_1 :=
forall (n: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  ((@Forall Z) (Z.gt (10)) ((@replace_Znth Z) (position) ((((2 * (Znth position data 0) ) + carry ) % ( 10 ) )) (data)) )
.

Definition count_double_hanoi_moves_entail_wit_5_split_goal_2 :=
forall (n: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (position) ((((2 * (Znth position data 0) ) + carry ) % ( 10 ) )) (data)) )
.

Definition count_double_hanoi_moves_entail_wit_5_split_goal_3 :=
forall (n: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (((HanoiDecimalValue (((@replace_Znth Z) (position) ((((2 * (Znth position data 0) ) + carry ) % ( 10 ) )) (data)))) + ((Z.pow (10) ((position + 1 ))) * ((((2 * (Znth position data 0) ) + carry ) ÷ 10 ) + (HanoiDecimalValue (((@sublist Z) ((position + 1 )) (61) (((@replace_Znth Z) (position) ((((2 * (Znth position data 0) ) + carry ) % ( 10 ) )) (data)))))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))
.

Definition count_double_hanoi_moves_entail_wit_5_split_goal_4 :=
forall (n: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  ((((2 * (Znth position data 0) ) + carry ) ÷ 10 ) <= 2)
.

Definition count_double_hanoi_moves_entail_wit_5_split_goal_5 :=
forall (n: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (0 <= (((2 * (Znth position data 0) ) + carry ) ÷ 10 ))
.

Definition count_double_hanoi_moves_entail_wit_6 :=
(
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position >= 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 data )
|--
  EX (data_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (0 <= (level + 1 )) ”
  &&  “ ((level + 1 ) <= n) ”
  &&  “ ((HanoiDecimalValue (data_2)) = ((Z.pow (2) (((level + 1 ) + 1 ))) - 2 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) data_2 ) ”
  &&  “ ((@Forall Z) (Z.gt (10)) data_2 ) ”
  &&  (IntArray.full digits 61 data_2 )
) \/
(
forall (n: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position >= 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  TT && emp 
|--
  “ ((HanoiDecimalValue (data)) = ((Z.pow (2) (((level + 1 ) + 1 ))) - 2 )) ”
  &&  emp
).

Definition count_double_hanoi_moves_entail_wit_6_split_goal_1 :=
forall (n: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position >= 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  ((HanoiDecimalValue (data)) = ((Z.pow (2) (((level + 1 ) + 1 ))) - 2 ))
.

Definition count_double_hanoi_moves_return_wit_1 :=
(
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z)  (PreH1 : (level >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level <= n)) (PreH6 : ((HanoiDecimalValue (data)) = ((Z.pow (2) ((level + 1 ))) - 2 ))) (PreH7 : ((@Forall Z) (Z.le (0)) data )) (PreH8 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 data )
|--
  EX (result: (@list Z)) ,
  “ (MinimumDoubleHanoiMoves n result ) ”
  &&  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  “ ((@Forall Z) (Z.gt (10)) result ) ”
  &&  (IntArray.full digits 61 result )
) \/
(
forall (n: Z) (data: (@list Z)) (level: Z)  (PreH1 : (level >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level <= n)) (PreH6 : ((HanoiDecimalValue (data)) = ((Z.pow (2) ((level + 1 ))) - 2 ))) (PreH7 : ((@Forall Z) (Z.le (0)) data )) (PreH8 : ((@Forall Z) (Z.gt (10)) data )),
  TT && emp 
|--
  “ (MinimumDoubleHanoiMoves n data ) ”
  &&  emp
).

Definition count_double_hanoi_moves_return_wit_1_split_goal_1 :=
forall (n: Z) (data: (@list Z)) (level: Z)  (PreH1 : (level >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level <= n)) (PreH6 : ((HanoiDecimalValue (data)) = ((Z.pow (2) ((level + 1 ))) - 2 ))) (PreH7 : ((@Forall Z) (Z.le (0)) data )) (PreH8 : ((@Forall Z) (Z.gt (10)) data )),
  (MinimumDoubleHanoiMoves n data )
.

Definition count_double_hanoi_moves_partial_solve_wit_1 :=
forall (n: Z) (digits: Z) (prefix: (@list Z)) (position: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= position)) (PreH5 : (position <= 61)) (PreH6 : ((HanoiDecimalValue (prefix)) = 0)) (PreH7 : ((@Forall Z) (Z.le (0)) prefix )) (PreH8 : ((@Forall Z) (Z.gt (10)) prefix )),
  (IntArray.seg digits 0 position prefix )
  **  (IntArray.undef_seg digits position 61 )
|--
  “ (position < 61) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= 61) ”
  &&  “ ((HanoiDecimalValue (prefix)) = 0) ”
  &&  “ ((@Forall Z) (Z.le (0)) prefix ) ”
  &&  “ ((@Forall Z) (Z.gt (10)) prefix ) ”
  &&  (((digits + (position * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg digits (position + 1 ) 61 )
  **  (IntArray.seg digits 0 position prefix )
.

Definition count_double_hanoi_moves_partial_solve_wit_2 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 data )
|--
  “ (position < 61) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (0 <= level) ”
  &&  “ (level < n) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= 61) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 2) ”
  &&  “ (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) data ) ”
  &&  “ ((@Forall Z) (Z.gt (10)) data ) ”
  &&  (((digits + (position * sizeof(INT)))) # Int  |-> (Znth position data 0))
  **  (IntArray.missing_i digits position 0 61 data )
.

Definition count_double_hanoi_moves_partial_solve_wit_3 :=
forall (n: Z) (digits: Z) (data: (@list Z)) (level: Z) (position: Z) (carry: Z)  (PreH1 : (position < 61)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (0 <= level)) (PreH5 : (level < n)) (PreH6 : (0 <= position)) (PreH7 : (position <= 61)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 2)) (PreH10 : (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 ))) (PreH11 : ((@Forall Z) (Z.le (0)) data )) (PreH12 : ((@Forall Z) (Z.gt (10)) data )),
  (IntArray.full digits 61 data )
|--
  “ (position < 61) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (0 <= level) ”
  &&  “ (level < n) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= 61) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 2) ”
  &&  “ (((HanoiDecimalValue (data)) + ((Z.pow (10) (position)) * (carry + (HanoiDecimalValue (((@sublist Z) (position) (61) (data)))) ) ) ) = ((Z.pow (2) ((level + 2 ))) - 2 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) data ) ”
  &&  “ ((@Forall Z) (Z.gt (10)) data ) ”
  &&  (((digits + (position * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i digits position 0 61 data )
.

Module Type VC_Correct.


Axiom proof_of_count_double_hanoi_moves_safety_wit_1 : count_double_hanoi_moves_safety_wit_1.
Axiom proof_of_count_double_hanoi_moves_safety_wit_2 : count_double_hanoi_moves_safety_wit_2.
Axiom proof_of_count_double_hanoi_moves_safety_wit_3 : count_double_hanoi_moves_safety_wit_3.
Axiom proof_of_count_double_hanoi_moves_safety_wit_4 : count_double_hanoi_moves_safety_wit_4.
Axiom proof_of_count_double_hanoi_moves_safety_wit_5 : count_double_hanoi_moves_safety_wit_5.
Axiom proof_of_count_double_hanoi_moves_safety_wit_6 : count_double_hanoi_moves_safety_wit_6.
Axiom proof_of_count_double_hanoi_moves_safety_wit_7 : count_double_hanoi_moves_safety_wit_7.
Axiom proof_of_count_double_hanoi_moves_safety_wit_8 : count_double_hanoi_moves_safety_wit_8.
Axiom proof_of_count_double_hanoi_moves_safety_wit_9 : count_double_hanoi_moves_safety_wit_9.
Axiom proof_of_count_double_hanoi_moves_safety_wit_10 : count_double_hanoi_moves_safety_wit_10.
Axiom proof_of_count_double_hanoi_moves_safety_wit_11 : count_double_hanoi_moves_safety_wit_11.
Axiom proof_of_count_double_hanoi_moves_safety_wit_12 : count_double_hanoi_moves_safety_wit_12.
Axiom proof_of_count_double_hanoi_moves_safety_wit_13 : count_double_hanoi_moves_safety_wit_13.
Axiom proof_of_count_double_hanoi_moves_safety_wit_14 : count_double_hanoi_moves_safety_wit_14.
Axiom proof_of_count_double_hanoi_moves_safety_wit_15 : count_double_hanoi_moves_safety_wit_15.
Axiom proof_of_count_double_hanoi_moves_safety_wit_16 : count_double_hanoi_moves_safety_wit_16.
Axiom proof_of_count_double_hanoi_moves_safety_wit_17 : count_double_hanoi_moves_safety_wit_17.
Axiom proof_of_count_double_hanoi_moves_safety_wit_18 : count_double_hanoi_moves_safety_wit_18.
Axiom proof_of_count_double_hanoi_moves_safety_wit_19 : count_double_hanoi_moves_safety_wit_19.
Axiom proof_of_count_double_hanoi_moves_safety_wit_20 : count_double_hanoi_moves_safety_wit_20.
Axiom proof_of_count_double_hanoi_moves_entail_wit_1 : count_double_hanoi_moves_entail_wit_1.
Axiom proof_of_count_double_hanoi_moves_entail_wit_2 : count_double_hanoi_moves_entail_wit_2.
Axiom proof_of_count_double_hanoi_moves_entail_wit_3 : count_double_hanoi_moves_entail_wit_3.
Axiom proof_of_count_double_hanoi_moves_entail_wit_4 : count_double_hanoi_moves_entail_wit_4.
Axiom proof_of_count_double_hanoi_moves_entail_wit_5 : count_double_hanoi_moves_entail_wit_5.
Axiom proof_of_count_double_hanoi_moves_entail_wit_6 : count_double_hanoi_moves_entail_wit_6.
Axiom proof_of_count_double_hanoi_moves_return_wit_1 : count_double_hanoi_moves_return_wit_1.
Axiom proof_of_count_double_hanoi_moves_partial_solve_wit_1 : count_double_hanoi_moves_partial_solve_wit_1.
Axiom proof_of_count_double_hanoi_moves_partial_solve_wit_2 : count_double_hanoi_moves_partial_solve_wit_2.
Axiom proof_of_count_double_hanoi_moves_partial_solve_wit_3 : count_double_hanoi_moves_partial_solve_wit_3.

End VC_Correct.
