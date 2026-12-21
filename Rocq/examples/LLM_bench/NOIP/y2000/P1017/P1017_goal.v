From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1017 Require Import P1017_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1017 Require Import P1017_c_program_spec.
Import P1017_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_lib.
Local Open Scope sac_scope.

(*----- Function P1017 -----*)

Definition P1017_safety_wit_1 :=
forall (n: Z) (base: Z) (digits: Z)  (PreH1 : ((-37336) <= n)) (PreH2 : (n <= 37336)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))),
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray.full_shape digits 32 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P1017_safety_wit_2 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((-20) <= base)) (PreH2 : (base <= (-2))) (PreH3 : ((-37336) <= n_2)) (PreH4 : (n_2 <= 37336)) (PreH5 : ((-37336) <= n)) (PreH6 : (n <= 37336)) (PreH7 : (0 <= len)) (PreH8 : (len < 32)) (PreH9 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH10 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH11 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH12 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH13 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH14 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P1017_safety_wit_3 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : (len <> 0)) (PreH2 : ((-20) <= base)) (PreH3 : (base <= (-2))) (PreH4 : ((-37336) <= n_2)) (PreH5 : (n_2 <= 37336)) (PreH6 : ((-37336) <= n)) (PreH7 : (n <= 37336)) (PreH8 : (0 <= len)) (PreH9 : (len < 32)) (PreH10 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH11 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH13 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH15 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P1017_safety_wit_4 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : (len = 0)) (PreH2 : ((-20) <= base)) (PreH3 : (base <= (-2))) (PreH4 : ((-37336) <= n_2)) (PreH5 : (n_2 <= 37336)) (PreH6 : ((-37336) <= n)) (PreH7 : (n <= 37336)) (PreH8 : (0 <= len)) (PreH9 : (len < 32)) (PreH10 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH11 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH13 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH15 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |->_)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ ((n_2 <> (INT_MIN)) \/ (base <> (-1))) ”
  &&  “ (base <> 0) ”
.

Definition P1017_safety_wit_5 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : (n_2 <> 0)) (PreH2 : (len <> 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |->_)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ ((n_2 <> (INT_MIN)) \/ (base <> (-1))) ”
  &&  “ (base <> 0) ”
.

Definition P1017_safety_wit_6 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : (len = 0)) (PreH2 : ((-20) <= base)) (PreH3 : (base <= (-2))) (PreH4 : ((-37336) <= n_2)) (PreH5 : (n_2 <= 37336)) (PreH6 : ((-37336) <= n)) (PreH7 : (n <= 37336)) (PreH8 : (0 <= len)) (PreH9 : (len < 32)) (PreH10 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH11 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH13 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH15 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> (n_2 % ( base ) ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ ((n_2 <> (INT_MIN)) \/ (base <> (-1))) ”
  &&  “ (base <> 0) ”
.

Definition P1017_safety_wit_7 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : (n_2 <> 0)) (PreH2 : (len <> 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> (n_2 % ( base ) ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ ((n_2 <> (INT_MIN)) \/ (base <> (-1))) ”
  &&  “ (base <> 0) ”
.

Definition P1017_safety_wit_8 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : (len = 0)) (PreH2 : ((-20) <= base)) (PreH3 : (base <= (-2))) (PreH4 : ((-37336) <= n_2)) (PreH5 : (n_2 <= 37336)) (PreH6 : ((-37336) <= n)) (PreH7 : (n <= 37336)) (PreH8 : (0 <= len)) (PreH9 : (len < 32)) (PreH10 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH11 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH13 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH15 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> (n_2 % ( base ) ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P1017_safety_wit_9 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : (n_2 <> 0)) (PreH2 : (len <> 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> (n_2 % ( base ) ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P1017_safety_wit_10 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> (n_2 % ( base ) ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ (((n_2 % ( base ) ) - base ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n_2 % ( base ) ) - base )) ”
.

Definition P1017_safety_wit_11 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> (n_2 % ( base ) ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ (((n_2 % ( base ) ) - base ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n_2 % ( base ) ) - base )) ”
.

Definition P1017_safety_wit_12 :=
(
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> ((n_2 % ( base ) ) - base ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ (((n_2 ÷ base ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n_2 ÷ base ) + 1 )) ”
) \/
(
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> ((n_2 % ( base ) ) - base ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ (((n_2 ÷ base ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n_2 ÷ base ) + 1 )) ”
).

Definition P1017_safety_wit_12_split_goal_1 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> ((n_2 % ( base ) ) - base ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ (((n_2 ÷ base ) + 1 ) <= INT_MAX) ”
.

Definition P1017_safety_wit_12_split_goal_2 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> ((n_2 % ( base ) ) - base ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ ((INT_MIN) <= ((n_2 ÷ base ) + 1 )) ”
.

Definition P1017_safety_wit_13 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> ((n_2 % ( base ) ) - base ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1017_safety_wit_14 :=
(
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> ((n_2 % ( base ) ) - base ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ (((n_2 ÷ base ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n_2 ÷ base ) + 1 )) ”
) \/
(
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> ((n_2 % ( base ) ) - base ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ (((n_2 ÷ base ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n_2 ÷ base ) + 1 )) ”
).

Definition P1017_safety_wit_14_split_goal_1 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> ((n_2 % ( base ) ) - base ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ (((n_2 ÷ base ) + 1 ) <= INT_MAX) ”
.

Definition P1017_safety_wit_14_split_goal_2 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> ((n_2 % ( base ) ) - base ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ ((INT_MIN) <= ((n_2 ÷ base ) + 1 )) ”
.

Definition P1017_safety_wit_15 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((( &( "rem" ) )) # Int  |-> ((n_2 % ( base ) ) - base ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full digits 32 contents )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1017_safety_wit_16 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 ((@replace_Znth Z) (len) (((n_2 % ( base ) ) - base )) (contents)) )
  **  ((( &( "rem" ) )) # Int  |-> ((n_2 % ( base ) ) - base ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> ((n_2 ÷ base ) + 1 ))
  **  ((( &( "len" ) )) # Int  |-> len)
|--
  “ ((len + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (len + 1 )) ”
.

Definition P1017_safety_wit_17 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 ((@replace_Znth Z) (len) (((n_2 % ( base ) ) - base )) (contents)) )
  **  ((( &( "rem" ) )) # Int  |-> ((n_2 % ( base ) ) - base ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> ((n_2 ÷ base ) + 1 ))
  **  ((( &( "len" ) )) # Int  |-> len)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1017_safety_wit_18 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 ((@replace_Znth Z) (len) (((n_2 % ( base ) ) - base )) (contents)) )
  **  ((( &( "rem" ) )) # Int  |-> ((n_2 % ( base ) ) - base ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> ((n_2 ÷ base ) + 1 ))
  **  ((( &( "len" ) )) # Int  |-> len)
|--
  “ ((len + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (len + 1 )) ”
.

Definition P1017_safety_wit_19 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 ((@replace_Znth Z) (len) (((n_2 % ( base ) ) - base )) (contents)) )
  **  ((( &( "rem" ) )) # Int  |-> ((n_2 % ( base ) ) - base ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> ((n_2 ÷ base ) + 1 ))
  **  ((( &( "len" ) )) # Int  |-> len)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1017_safety_wit_20 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 ((@replace_Znth Z) (len) ((n_2 % ( base ) )) (contents)) )
  **  ((( &( "rem" ) )) # Int  |-> (n_2 % ( base ) ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
|--
  “ ((len + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (len + 1 )) ”
.

Definition P1017_safety_wit_21 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 ((@replace_Znth Z) (len) ((n_2 % ( base ) )) (contents)) )
  **  ((( &( "rem" ) )) # Int  |-> (n_2 % ( base ) ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1017_safety_wit_22 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 ((@replace_Znth Z) (len) ((n_2 % ( base ) )) (contents)) )
  **  ((( &( "rem" ) )) # Int  |-> (n_2 % ( base ) ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
|--
  “ ((len + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (len + 1 )) ”
.

Definition P1017_safety_wit_23 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 ((@replace_Znth Z) (len) ((n_2 % ( base ) )) (contents)) )
  **  ((( &( "rem" ) )) # Int  |-> (n_2 % ( base ) ))
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> (n_2 ÷ base ))
  **  ((( &( "len" ) )) # Int  |-> len)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1017_entail_wit_1 :=
(
forall (n: Z) (base: Z) (digits: Z)  (PreH1 : ((-37336) <= n)) (PreH2 : (n <= 37336)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))),
  (IntArray.full_shape digits 32 )
|--
  EX (contents: (@list Z)) ,
  “ ((-20) <= base) ”
  &&  “ (base <= (-2)) ”
  &&  “ ((-37336) <= n) ”
  &&  “ (n <= 37336) ”
  &&  “ ((-37336) <= n) ”
  &&  “ (n <= 37336) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 32) ”
  &&  “ (((Z.pow (2) (0)) * (NegBaseMagnitude (n)) ) <= 112008) ”
  &&  “ (((NegBaseValue (base) (((@sublist Z) (0) (0) (contents)))) + ((Z.pow (base) (0)) * n ) ) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (contents)) ) ”
  &&  “ ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (0) (contents)) ) ”
  &&  “ ((n = 0) -> ((n = 0) /\ (0 <= 1))) ”
  &&  “ ((((0 < 0) /\ (n = 0)) /\ (n <> 0)) -> ((Znth (0 - 1 ) contents 0) <> 0)) ”
  &&  (IntArray.full digits 32 contents )
) \/
(
forall (n: Z) (base: Z) (digits: Z)  (PreH1 : ((-37336) <= n)) (PreH2 : (n <= 37336)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))),
  (IntArray.full_shape digits 32 )
|--
  EX (contents: (@list Z)) ,
  “ ((-20) <= base) ”
  &&  “ (base <= (-2)) ”
  &&  “ ((-37336) <= n) ”
  &&  “ (n <= 37336) ”
  &&  “ ((-37336) <= n) ”
  &&  “ (n <= 37336) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 32) ”
  &&  “ (((Z.pow (2) (0)) * (NegBaseMagnitude (n)) ) <= 112008) ”
  &&  “ (((NegBaseValue (base) (((@sublist Z) (0) (0) (contents)))) + ((Z.pow (base) (0)) * n ) ) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (contents)) ) ”
  &&  “ ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (0) (contents)) ) ”
  &&  “ ((n = 0) -> ((n = 0) /\ (0 <= 1))) ”
  &&  “ ((((0 < 0) /\ (n = 0)) /\ (n <> 0)) -> ((Znth (0 - 1 ) contents 0) <> 0)) ”
  &&  (IntArray.full digits 32 contents )
).

Definition P1017_entail_wit_2_1 :=
(
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 ((@replace_Znth Z) (len) (((n_2 % ( base ) ) - base )) (contents)) )
|--
  EX (contents_2: (@list Z)) ,
  “ ((-20) <= base) ”
  &&  “ (base <= (-2)) ”
  &&  “ ((-37336) <= ((n_2 ÷ base ) + 1 )) ”
  &&  “ (((n_2 ÷ base ) + 1 ) <= 37336) ”
  &&  “ ((-37336) <= n) ”
  &&  “ (n <= 37336) ”
  &&  “ (0 <= (len + 1 )) ”
  &&  “ ((len + 1 ) < 32) ”
  &&  “ (((Z.pow (2) ((len + 1 ))) * (NegBaseMagnitude (((n_2 ÷ base ) + 1 ))) ) <= 112008) ”
  &&  “ (((NegBaseValue (base) (((@sublist Z) (0) ((len + 1 )) (contents_2)))) + ((Z.pow (base) ((len + 1 ))) * ((n_2 ÷ base ) + 1 ) ) ) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((len + 1 )) (contents_2)) ) ”
  &&  “ ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) ((len + 1 )) (contents_2)) ) ”
  &&  “ ((n = 0) -> ((((n_2 ÷ base ) + 1 ) = 0) /\ ((len + 1 ) <= 1))) ”
  &&  “ ((((0 < (len + 1 )) /\ (((n_2 ÷ base ) + 1 ) = 0)) /\ (n <> 0)) -> ((Znth ((len + 1 ) - 1 ) contents_2 0) <> 0)) ”
  &&  (IntArray.full digits 32 contents_2 )
) \/
(
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  TT && emp 
|--
  “ ((((0 < (0 + 1 )) /\ (((n_2 ÷ base ) + 1 ) = 0)) /\ (n <> 0)) -> ((Znth ((0 + 1 ) - 1 ) ((@replace_Znth Z) (0) (((n_2 % ( base ) ) - base )) (contents)) 0) <> 0)) ”
  &&  “ ((n = 0) -> ((((n_2 ÷ base ) + 1 ) = 0) /\ ((0 + 1 ) <= 1))) ”
  &&  “ ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) ((0 + 1 )) (((@replace_Znth Z) (0) (((n_2 % ( base ) ) - base )) (contents)))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((0 + 1 )) (((@replace_Znth Z) (0) (((n_2 % ( base ) ) - base )) (contents)))) ) ”
  &&  “ (((NegBaseValue (base) (((@sublist Z) (0) ((0 + 1 )) (((@replace_Znth Z) (0) (((n_2 % ( base ) ) - base )) (contents)))))) + ((Z.pow (base) ((0 + 1 ))) * ((n_2 ÷ base ) + 1 ) ) ) = n) ”
  &&  “ (((Z.pow (2) ((0 + 1 ))) * (NegBaseMagnitude (((n_2 ÷ base ) + 1 ))) ) <= 112008) ”
  &&  “ (((n_2 ÷ base ) + 1 ) <= 37336) ”
  &&  “ ((-37336) <= ((n_2 ÷ base ) + 1 )) ”
  &&  emp
).

Definition P1017_entail_wit_2_1_split_goal_1 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((((0 < (0 + 1 )) /\ (((n_2 ÷ base ) + 1 ) = 0)) /\ (n <> 0)) -> ((Znth ((0 + 1 ) - 1 ) ((@replace_Znth Z) (0) (((n_2 % ( base ) ) - base )) (contents)) 0) <> 0))
.

Definition P1017_entail_wit_2_1_split_goal_2 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((n = 0) -> ((((n_2 ÷ base ) + 1 ) = 0) /\ ((0 + 1 ) <= 1)))
.

Definition P1017_entail_wit_2_1_split_goal_3 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) ((0 + 1 )) (((@replace_Znth Z) (0) (((n_2 % ( base ) ) - base )) (contents)))) )
.

Definition P1017_entail_wit_2_1_split_goal_4 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((0 + 1 )) (((@replace_Znth Z) (0) (((n_2 % ( base ) ) - base )) (contents)))) )
.

Definition P1017_entail_wit_2_1_split_goal_5 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (((NegBaseValue (base) (((@sublist Z) (0) ((0 + 1 )) (((@replace_Znth Z) (0) (((n_2 % ( base ) ) - base )) (contents)))))) + ((Z.pow (base) ((0 + 1 ))) * ((n_2 ÷ base ) + 1 ) ) ) = n)
.

Definition P1017_entail_wit_2_1_split_goal_6 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (((Z.pow (2) ((0 + 1 ))) * (NegBaseMagnitude (((n_2 ÷ base ) + 1 ))) ) <= 112008)
.

Definition P1017_entail_wit_2_1_split_goal_7 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (((n_2 ÷ base ) + 1 ) <= 37336)
.

Definition P1017_entail_wit_2_1_split_goal_8 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((-37336) <= ((n_2 ÷ base ) + 1 ))
.

Definition P1017_entail_wit_2_2 :=
(
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 ((@replace_Znth Z) (len) (((n_2 % ( base ) ) - base )) (contents)) )
|--
  EX (contents_2: (@list Z)) ,
  “ ((-20) <= base) ”
  &&  “ (base <= (-2)) ”
  &&  “ ((-37336) <= ((n_2 ÷ base ) + 1 )) ”
  &&  “ (((n_2 ÷ base ) + 1 ) <= 37336) ”
  &&  “ ((-37336) <= n) ”
  &&  “ (n <= 37336) ”
  &&  “ (0 <= (len + 1 )) ”
  &&  “ ((len + 1 ) < 32) ”
  &&  “ (((Z.pow (2) ((len + 1 ))) * (NegBaseMagnitude (((n_2 ÷ base ) + 1 ))) ) <= 112008) ”
  &&  “ (((NegBaseValue (base) (((@sublist Z) (0) ((len + 1 )) (contents_2)))) + ((Z.pow (base) ((len + 1 ))) * ((n_2 ÷ base ) + 1 ) ) ) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((len + 1 )) (contents_2)) ) ”
  &&  “ ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) ((len + 1 )) (contents_2)) ) ”
  &&  “ ((n = 0) -> ((((n_2 ÷ base ) + 1 ) = 0) /\ ((len + 1 ) <= 1))) ”
  &&  “ ((((0 < (len + 1 )) /\ (((n_2 ÷ base ) + 1 ) = 0)) /\ (n <> 0)) -> ((Znth ((len + 1 ) - 1 ) contents_2 0) <> 0)) ”
  &&  (IntArray.full digits 32 contents_2 )
) \/
(
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  TT && emp 
|--
  “ ((((0 < (len + 1 )) /\ (((n_2 ÷ base ) + 1 ) = 0)) /\ (n <> 0)) -> ((Znth ((len + 1 ) - 1 ) ((@replace_Znth Z) (len) (((n_2 % ( base ) ) - base )) (contents)) 0) <> 0)) ”
  &&  “ ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) ((len + 1 )) (((@replace_Znth Z) (len) (((n_2 % ( base ) ) - base )) (contents)))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((len + 1 )) (((@replace_Znth Z) (len) (((n_2 % ( base ) ) - base )) (contents)))) ) ”
  &&  “ (((NegBaseValue (base) (((@sublist Z) (0) ((len + 1 )) (((@replace_Znth Z) (len) (((n_2 % ( base ) ) - base )) (contents)))))) + ((Z.pow (base) ((len + 1 ))) * ((n_2 ÷ base ) + 1 ) ) ) = n) ”
  &&  “ (((Z.pow (2) ((len + 1 ))) * (NegBaseMagnitude (((n_2 ÷ base ) + 1 ))) ) <= 112008) ”
  &&  “ ((len + 1 ) < 32) ”
  &&  “ (((n_2 ÷ base ) + 1 ) <= 37336) ”
  &&  “ ((-37336) <= ((n_2 ÷ base ) + 1 )) ”
  &&  emp
).

Definition P1017_entail_wit_2_2_split_goal_1 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((((0 < (len + 1 )) /\ (((n_2 ÷ base ) + 1 ) = 0)) /\ (n <> 0)) -> ((Znth ((len + 1 ) - 1 ) ((@replace_Znth Z) (len) (((n_2 % ( base ) ) - base )) (contents)) 0) <> 0))
.

Definition P1017_entail_wit_2_2_split_goal_2 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) ((len + 1 )) (((@replace_Znth Z) (len) (((n_2 % ( base ) ) - base )) (contents)))) )
.

Definition P1017_entail_wit_2_2_split_goal_3 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((len + 1 )) (((@replace_Znth Z) (len) (((n_2 % ( base ) ) - base )) (contents)))) )
.

Definition P1017_entail_wit_2_2_split_goal_4 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (((NegBaseValue (base) (((@sublist Z) (0) ((len + 1 )) (((@replace_Znth Z) (len) (((n_2 % ( base ) ) - base )) (contents)))))) + ((Z.pow (base) ((len + 1 ))) * ((n_2 ÷ base ) + 1 ) ) ) = n)
.

Definition P1017_entail_wit_2_2_split_goal_5 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (((Z.pow (2) ((len + 1 ))) * (NegBaseMagnitude (((n_2 ÷ base ) + 1 ))) ) <= 112008)
.

Definition P1017_entail_wit_2_2_split_goal_6 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((len + 1 ) < 32)
.

Definition P1017_entail_wit_2_2_split_goal_7 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (((n_2 ÷ base ) + 1 ) <= 37336)
.

Definition P1017_entail_wit_2_2_split_goal_8 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((-37336) <= ((n_2 ÷ base ) + 1 ))
.

Definition P1017_entail_wit_2_3 :=
(
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 ((@replace_Znth Z) (len) ((n_2 % ( base ) )) (contents)) )
|--
  EX (contents_2: (@list Z)) ,
  “ ((-20) <= base) ”
  &&  “ (base <= (-2)) ”
  &&  “ ((-37336) <= (n_2 ÷ base )) ”
  &&  “ ((n_2 ÷ base ) <= 37336) ”
  &&  “ ((-37336) <= n) ”
  &&  “ (n <= 37336) ”
  &&  “ (0 <= (len + 1 )) ”
  &&  “ ((len + 1 ) < 32) ”
  &&  “ (((Z.pow (2) ((len + 1 ))) * (NegBaseMagnitude ((n_2 ÷ base ))) ) <= 112008) ”
  &&  “ (((NegBaseValue (base) (((@sublist Z) (0) ((len + 1 )) (contents_2)))) + ((Z.pow (base) ((len + 1 ))) * (n_2 ÷ base ) ) ) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((len + 1 )) (contents_2)) ) ”
  &&  “ ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) ((len + 1 )) (contents_2)) ) ”
  &&  “ ((n = 0) -> (((n_2 ÷ base ) = 0) /\ ((len + 1 ) <= 1))) ”
  &&  “ ((((0 < (len + 1 )) /\ ((n_2 ÷ base ) = 0)) /\ (n <> 0)) -> ((Znth ((len + 1 ) - 1 ) contents_2 0) <> 0)) ”
  &&  (IntArray.full digits 32 contents_2 )
) \/
(
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  TT && emp 
|--
  “ ((((0 < (0 + 1 )) /\ ((n_2 ÷ base ) = 0)) /\ (n <> 0)) -> ((Znth ((0 + 1 ) - 1 ) ((@replace_Znth Z) (0) ((n_2 % ( base ) )) (contents)) 0) <> 0)) ”
  &&  “ ((n = 0) -> (((n_2 ÷ base ) = 0) /\ ((0 + 1 ) <= 1))) ”
  &&  “ ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) ((0 + 1 )) (((@replace_Znth Z) (0) ((n_2 % ( base ) )) (contents)))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((0 + 1 )) (((@replace_Znth Z) (0) ((n_2 % ( base ) )) (contents)))) ) ”
  &&  “ (((NegBaseValue (base) (((@sublist Z) (0) ((0 + 1 )) (((@replace_Znth Z) (0) ((n_2 % ( base ) )) (contents)))))) + ((Z.pow (base) ((0 + 1 ))) * (n_2 ÷ base ) ) ) = n) ”
  &&  “ (((Z.pow (2) ((0 + 1 ))) * (NegBaseMagnitude ((n_2 ÷ base ))) ) <= 112008) ”
  &&  “ ((n_2 ÷ base ) <= 37336) ”
  &&  “ ((-37336) <= (n_2 ÷ base )) ”
  &&  emp
).

Definition P1017_entail_wit_2_3_split_goal_1 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((((0 < (0 + 1 )) /\ ((n_2 ÷ base ) = 0)) /\ (n <> 0)) -> ((Znth ((0 + 1 ) - 1 ) ((@replace_Znth Z) (0) ((n_2 % ( base ) )) (contents)) 0) <> 0))
.

Definition P1017_entail_wit_2_3_split_goal_2 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((n = 0) -> (((n_2 ÷ base ) = 0) /\ ((0 + 1 ) <= 1)))
.

Definition P1017_entail_wit_2_3_split_goal_3 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) ((0 + 1 )) (((@replace_Znth Z) (0) ((n_2 % ( base ) )) (contents)))) )
.

Definition P1017_entail_wit_2_3_split_goal_4 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((0 + 1 )) (((@replace_Znth Z) (0) ((n_2 % ( base ) )) (contents)))) )
.

Definition P1017_entail_wit_2_3_split_goal_5 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (((NegBaseValue (base) (((@sublist Z) (0) ((0 + 1 )) (((@replace_Znth Z) (0) ((n_2 % ( base ) )) (contents)))))) + ((Z.pow (base) ((0 + 1 ))) * (n_2 ÷ base ) ) ) = n)
.

Definition P1017_entail_wit_2_3_split_goal_6 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (((Z.pow (2) ((0 + 1 ))) * (NegBaseMagnitude ((n_2 ÷ base ))) ) <= 112008)
.

Definition P1017_entail_wit_2_3_split_goal_7 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((n_2 ÷ base ) <= 37336)
.

Definition P1017_entail_wit_2_3_split_goal_8 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((-37336) <= (n_2 ÷ base ))
.

Definition P1017_entail_wit_2_4 :=
(
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 ((@replace_Znth Z) (len) ((n_2 % ( base ) )) (contents)) )
|--
  EX (contents_2: (@list Z)) ,
  “ ((-20) <= base) ”
  &&  “ (base <= (-2)) ”
  &&  “ ((-37336) <= (n_2 ÷ base )) ”
  &&  “ ((n_2 ÷ base ) <= 37336) ”
  &&  “ ((-37336) <= n) ”
  &&  “ (n <= 37336) ”
  &&  “ (0 <= (len + 1 )) ”
  &&  “ ((len + 1 ) < 32) ”
  &&  “ (((Z.pow (2) ((len + 1 ))) * (NegBaseMagnitude ((n_2 ÷ base ))) ) <= 112008) ”
  &&  “ (((NegBaseValue (base) (((@sublist Z) (0) ((len + 1 )) (contents_2)))) + ((Z.pow (base) ((len + 1 ))) * (n_2 ÷ base ) ) ) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((len + 1 )) (contents_2)) ) ”
  &&  “ ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) ((len + 1 )) (contents_2)) ) ”
  &&  “ ((n = 0) -> (((n_2 ÷ base ) = 0) /\ ((len + 1 ) <= 1))) ”
  &&  “ ((((0 < (len + 1 )) /\ ((n_2 ÷ base ) = 0)) /\ (n <> 0)) -> ((Znth ((len + 1 ) - 1 ) contents_2 0) <> 0)) ”
  &&  (IntArray.full digits 32 contents_2 )
) \/
(
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  TT && emp 
|--
  “ ((((0 < (len + 1 )) /\ ((n_2 ÷ base ) = 0)) /\ (n <> 0)) -> ((Znth ((len + 1 ) - 1 ) ((@replace_Znth Z) (len) ((n_2 % ( base ) )) (contents)) 0) <> 0)) ”
  &&  “ ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) ((len + 1 )) (((@replace_Znth Z) (len) ((n_2 % ( base ) )) (contents)))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((len + 1 )) (((@replace_Znth Z) (len) ((n_2 % ( base ) )) (contents)))) ) ”
  &&  “ (((NegBaseValue (base) (((@sublist Z) (0) ((len + 1 )) (((@replace_Znth Z) (len) ((n_2 % ( base ) )) (contents)))))) + ((Z.pow (base) ((len + 1 ))) * (n_2 ÷ base ) ) ) = n) ”
  &&  “ (((Z.pow (2) ((len + 1 ))) * (NegBaseMagnitude ((n_2 ÷ base ))) ) <= 112008) ”
  &&  “ ((len + 1 ) < 32) ”
  &&  “ ((n_2 ÷ base ) <= 37336) ”
  &&  “ ((-37336) <= (n_2 ÷ base )) ”
  &&  emp
).

Definition P1017_entail_wit_2_4_split_goal_1 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((((0 < (len + 1 )) /\ ((n_2 ÷ base ) = 0)) /\ (n <> 0)) -> ((Znth ((len + 1 ) - 1 ) ((@replace_Znth Z) (len) ((n_2 % ( base ) )) (contents)) 0) <> 0))
.

Definition P1017_entail_wit_2_4_split_goal_2 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) ((len + 1 )) (((@replace_Znth Z) (len) ((n_2 % ( base ) )) (contents)))) )
.

Definition P1017_entail_wit_2_4_split_goal_3 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((len + 1 )) (((@replace_Znth Z) (len) ((n_2 % ( base ) )) (contents)))) )
.

Definition P1017_entail_wit_2_4_split_goal_4 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (((NegBaseValue (base) (((@sublist Z) (0) ((len + 1 )) (((@replace_Znth Z) (len) ((n_2 % ( base ) )) (contents)))))) + ((Z.pow (base) ((len + 1 ))) * (n_2 ÷ base ) ) ) = n)
.

Definition P1017_entail_wit_2_4_split_goal_5 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (((Z.pow (2) ((len + 1 ))) * (NegBaseMagnitude ((n_2 ÷ base ))) ) <= 112008)
.

Definition P1017_entail_wit_2_4_split_goal_6 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((len + 1 ) < 32)
.

Definition P1017_entail_wit_2_4_split_goal_7 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((n_2 ÷ base ) <= 37336)
.

Definition P1017_entail_wit_2_4_split_goal_8 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  ((-37336) <= (n_2 ÷ base ))
.

Definition P1017_return_wit_1 :=
(
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : (n_2 = 0)) (PreH2 : (len <> 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 contents )
|--
  EX (contents_2: (@list Z)) ,
  “ (NegativeBaseRepresentation n base ((@sublist Z) (0) (len) (contents_2)) ) ”
  &&  (IntArray.full digits 32 contents_2 )
) \/
(
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : (n_2 = 0)) (PreH2 : (len <> 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  TT && emp 
|--
  “ (NegativeBaseRepresentation n base ((@sublist Z) (0) (len) (contents)) ) ”
  &&  emp
).

Definition P1017_return_wit_1_split_goal_1 :=
forall (n: Z) (base: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : (n_2 = 0)) (PreH2 : (len <> 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (NegativeBaseRepresentation n base ((@sublist Z) (0) (len) (contents)) )
.

Definition P1017_partial_solve_wit_1 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 contents )
|--
  “ ((n_2 % ( base ) ) < 0) ”
  &&  “ (len = 0) ”
  &&  “ ((-20) <= base) ”
  &&  “ (base <= (-2)) ”
  &&  “ ((-37336) <= n_2) ”
  &&  “ (n_2 <= 37336) ”
  &&  “ ((-37336) <= n) ”
  &&  “ (n <= 37336) ”
  &&  “ (0 <= len) ”
  &&  “ (len < 32) ”
  &&  “ (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008) ”
  &&  “ (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) ) ”
  &&  “ ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) ) ”
  &&  “ ((n = 0) -> ((n_2 = 0) /\ (len <= 1))) ”
  &&  “ ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0)) ”
  &&  (((digits + (len * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i digits len 0 32 contents )
.

Definition P1017_partial_solve_wit_2 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) < 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 contents )
|--
  “ ((n_2 % ( base ) ) < 0) ”
  &&  “ (n_2 <> 0) ”
  &&  “ (len <> 0) ”
  &&  “ ((-20) <= base) ”
  &&  “ (base <= (-2)) ”
  &&  “ ((-37336) <= n_2) ”
  &&  “ (n_2 <= 37336) ”
  &&  “ ((-37336) <= n) ”
  &&  “ (n <= 37336) ”
  &&  “ (0 <= len) ”
  &&  “ (len < 32) ”
  &&  “ (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008) ”
  &&  “ (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) ) ”
  &&  “ ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) ) ”
  &&  “ ((n = 0) -> ((n_2 = 0) /\ (len <= 1))) ”
  &&  “ ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0)) ”
  &&  (((digits + (len * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i digits len 0 32 contents )
.

Definition P1017_partial_solve_wit_3 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (len = 0)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : (0 <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH14 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH16 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 contents )
|--
  “ ((n_2 % ( base ) ) >= 0) ”
  &&  “ (len = 0) ”
  &&  “ ((-20) <= base) ”
  &&  “ (base <= (-2)) ”
  &&  “ ((-37336) <= n_2) ”
  &&  “ (n_2 <= 37336) ”
  &&  “ ((-37336) <= n) ”
  &&  “ (n <= 37336) ”
  &&  “ (0 <= len) ”
  &&  “ (len < 32) ”
  &&  “ (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008) ”
  &&  “ (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) ) ”
  &&  “ ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) ) ”
  &&  “ ((n = 0) -> ((n_2 = 0) /\ (len <= 1))) ”
  &&  “ ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0)) ”
  &&  (((digits + (len * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i digits len 0 32 contents )
.

Definition P1017_partial_solve_wit_4 :=
forall (n: Z) (base: Z) (digits: Z) (contents: (@list Z)) (n_2: Z) (len: Z)  (PreH1 : ((n_2 % ( base ) ) >= 0)) (PreH2 : (n_2 <> 0)) (PreH3 : (len <> 0)) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : (0 <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n)) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) )) (PreH15 : ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) )) (PreH16 : ((n = 0) -> ((n_2 = 0) /\ (len <= 1)))) (PreH17 : ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0))),
  (IntArray.full digits 32 contents )
|--
  “ ((n_2 % ( base ) ) >= 0) ”
  &&  “ (n_2 <> 0) ”
  &&  “ (len <> 0) ”
  &&  “ ((-20) <= base) ”
  &&  “ (base <= (-2)) ”
  &&  “ ((-37336) <= n_2) ”
  &&  “ (n_2 <= 37336) ”
  &&  “ ((-37336) <= n) ”
  &&  “ (n <= 37336) ”
  &&  “ (0 <= len) ”
  &&  “ (len < 32) ”
  &&  “ (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2)) ) <= 112008) ”
  &&  “ (((NegBaseValue (base) (((@sublist Z) (0) (len) (contents)))) + ((Z.pow (base) (len)) * n_2 ) ) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (len) (contents)) ) ”
  &&  “ ((@Forall Z) (Z.gt ((-base))) ((@sublist Z) (0) (len) (contents)) ) ”
  &&  “ ((n = 0) -> ((n_2 = 0) /\ (len <= 1))) ”
  &&  “ ((((0 < len) /\ (n_2 = 0)) /\ (n <> 0)) -> ((Znth (len - 1 ) contents 0) <> 0)) ”
  &&  (((digits + (len * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i digits len 0 32 contents )
.

Module Type VC_Correct.


Axiom proof_of_P1017_safety_wit_1 : P1017_safety_wit_1.
Axiom proof_of_P1017_safety_wit_2 : P1017_safety_wit_2.
Axiom proof_of_P1017_safety_wit_3 : P1017_safety_wit_3.
Axiom proof_of_P1017_safety_wit_4 : P1017_safety_wit_4.
Axiom proof_of_P1017_safety_wit_5 : P1017_safety_wit_5.
Axiom proof_of_P1017_safety_wit_6 : P1017_safety_wit_6.
Axiom proof_of_P1017_safety_wit_7 : P1017_safety_wit_7.
Axiom proof_of_P1017_safety_wit_8 : P1017_safety_wit_8.
Axiom proof_of_P1017_safety_wit_9 : P1017_safety_wit_9.
Axiom proof_of_P1017_safety_wit_10 : P1017_safety_wit_10.
Axiom proof_of_P1017_safety_wit_11 : P1017_safety_wit_11.
Axiom proof_of_P1017_safety_wit_12 : P1017_safety_wit_12.
Axiom proof_of_P1017_safety_wit_13 : P1017_safety_wit_13.
Axiom proof_of_P1017_safety_wit_14 : P1017_safety_wit_14.
Axiom proof_of_P1017_safety_wit_15 : P1017_safety_wit_15.
Axiom proof_of_P1017_safety_wit_16 : P1017_safety_wit_16.
Axiom proof_of_P1017_safety_wit_17 : P1017_safety_wit_17.
Axiom proof_of_P1017_safety_wit_18 : P1017_safety_wit_18.
Axiom proof_of_P1017_safety_wit_19 : P1017_safety_wit_19.
Axiom proof_of_P1017_safety_wit_20 : P1017_safety_wit_20.
Axiom proof_of_P1017_safety_wit_21 : P1017_safety_wit_21.
Axiom proof_of_P1017_safety_wit_22 : P1017_safety_wit_22.
Axiom proof_of_P1017_safety_wit_23 : P1017_safety_wit_23.
Axiom proof_of_P1017_entail_wit_1 : P1017_entail_wit_1.
Axiom proof_of_P1017_entail_wit_2_1 : P1017_entail_wit_2_1.
Axiom proof_of_P1017_entail_wit_2_2 : P1017_entail_wit_2_2.
Axiom proof_of_P1017_entail_wit_2_3 : P1017_entail_wit_2_3.
Axiom proof_of_P1017_entail_wit_2_4 : P1017_entail_wit_2_4.
Axiom proof_of_P1017_return_wit_1 : P1017_return_wit_1.
Axiom proof_of_P1017_partial_solve_wit_1 : P1017_partial_solve_wit_1.
Axiom proof_of_P1017_partial_solve_wit_2 : P1017_partial_solve_wit_2.
Axiom proof_of_P1017_partial_solve_wit_3 : P1017_partial_solve_wit_3.
Axiom proof_of_P1017_partial_solve_wit_4 : P1017_partial_solve_wit_4.

End VC_Correct.
