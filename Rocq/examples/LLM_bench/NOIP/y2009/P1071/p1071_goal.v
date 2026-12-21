From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2009.P1071 Require Import p1071_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2009.P1071 Require Import p1071_c_program_spec.
Import p1071_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2009.P1071.p1071_lib.
Local Open Scope sac_scope.

(*----- Function decode_message -----*)

Definition decode_message_safety_wit_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z)  (PreH1 : (1 <= training_size)) (PreH2 : (training_size <= 100)) (PreH3 : (1 <= message_size)) (PreH4 : (message_size <= 100)) (PreH5 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH6 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH7 : (((@Zlength Z) (message_letters)) = message_size)) (PreH8 : (((@Zlength Z) (original_output)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition decode_message_safety_wit_2 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z)  (PreH1 : (training_index < training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index <= training_size)) (PreH14 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH15 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "training_index" ) )) # Int  |-> training_index)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition decode_message_safety_wit_3 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) <> (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) = (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "training_index" ) )) # Int  |-> training_index)
  **  ((( &( "earlier_index" ) )) # Int  |-> earlier_index)
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition decode_message_safety_wit_4 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) = (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) <> (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "training_index" ) )) # Int  |-> training_index)
  **  ((( &( "earlier_index" ) )) # Int  |-> earlier_index)
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition decode_message_safety_wit_5 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) = (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) = (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "training_index" ) )) # Int  |-> training_index)
  **  ((( &( "earlier_index" ) )) # Int  |-> earlier_index)
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ ((earlier_index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (earlier_index + 1 )) ”
.

Definition decode_message_safety_wit_6 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) = (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) = (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "training_index" ) )) # Int  |-> training_index)
  **  ((( &( "earlier_index" ) )) # Int  |-> earlier_index)
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition decode_message_safety_wit_7 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) <> (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) <> (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "training_index" ) )) # Int  |-> training_index)
  **  ((( &( "earlier_index" ) )) # Int  |-> earlier_index)
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ ((earlier_index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (earlier_index + 1 )) ”
.

Definition decode_message_safety_wit_8 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) <> (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) <> (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "training_index" ) )) # Int  |-> training_index)
  **  ((( &( "earlier_index" ) )) # Int  |-> earlier_index)
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition decode_message_safety_wit_9 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : (earlier_index >= training_index)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index < training_size)) (PreH14 : (0 <= earlier_index)) (PreH15 : (earlier_index <= training_index)) (PreH16 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH17 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH18 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "training_index" ) )) # Int  |-> training_index)
  **  ((( &( "earlier_index" ) )) # Int  |-> earlier_index)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ ((training_index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (training_index + 1 )) ”
.

Definition decode_message_safety_wit_10 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : (earlier_index >= training_index)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index < training_size)) (PreH14 : (0 <= earlier_index)) (PreH15 : (earlier_index <= training_index)) (PreH16 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH17 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH18 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "training_index" ) )) # Int  |-> training_index)
  **  ((( &( "earlier_index" ) )) # Int  |-> earlier_index)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition decode_message_safety_wit_11 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z)  (PreH1 : (training_index >= training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index <= training_size)) (PreH14 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH15 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "training_index" ) )) # Int  |-> training_index)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (65 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65) ”
.

Definition decode_message_safety_wit_12 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z)  (PreH1 : (1 <= training_size)) (PreH2 : (training_size <= 100)) (PreH3 : (1 <= message_size)) (PreH4 : (message_size <= 100)) (PreH5 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH6 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH7 : (((@Zlength Z) (message_letters)) = message_size)) (PreH8 : (Uppercase cipher_letters )) (PreH9 : (Uppercase plain_letters )) (PreH10 : (Uppercase message_letters )) (PreH11 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH12 : (65 <= plain_letter)) (PreH13 : (plain_letter <= 91)) (PreH14 : (CoveredPrefix plain_letters plain_letter )) (PreH15 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "plain_letter" ) )) # Int  |-> plain_letter)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (90 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 90) ”
.

Definition decode_message_safety_wit_13 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z)  (PreH1 : (plain_letter <= 90)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH13 : (65 <= plain_letter)) (PreH14 : (plain_letter <= 91)) (PreH15 : (CoveredPrefix plain_letters plain_letter )) (PreH16 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "plain_letter" ) )) # Int  |-> plain_letter)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition decode_message_safety_wit_14 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z)  (PreH1 : (plain_letter <= 90)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH13 : (65 <= plain_letter)) (PreH14 : (plain_letter <= 91)) (PreH15 : (CoveredPrefix plain_letters plain_letter )) (PreH16 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "plain_letter" ) )) # Int  |-> plain_letter)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |-> 0)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition decode_message_safety_wit_15 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : ((Znth search_index plain_letters 0) = plain_letter)) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "plain_letter" ) )) # Int  |-> plain_letter)
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition decode_message_safety_wit_16 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : ((Znth search_index plain_letters 0) = plain_letter)) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "plain_letter" ) )) # Int  |-> plain_letter)
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "seen" ) )) # Int  |-> 1)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ ((search_index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (search_index + 1 )) ”
.

Definition decode_message_safety_wit_17 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : ((Znth search_index plain_letters 0) = plain_letter)) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "plain_letter" ) )) # Int  |-> plain_letter)
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "seen" ) )) # Int  |-> 1)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition decode_message_safety_wit_18 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : ((Znth search_index plain_letters 0) <> plain_letter)) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "plain_letter" ) )) # Int  |-> plain_letter)
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ ((search_index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (search_index + 1 )) ”
.

Definition decode_message_safety_wit_19 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : ((Znth search_index plain_letters 0) <> plain_letter)) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "plain_letter" ) )) # Int  |-> plain_letter)
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition decode_message_safety_wit_20 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : (search_index >= training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH13 : (65 <= plain_letter)) (PreH14 : (plain_letter <= 90)) (PreH15 : (CoveredPrefix plain_letters plain_letter )) (PreH16 : (0 <= search_index)) (PreH17 : (search_index <= training_size)) (PreH18 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH19 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "plain_letter" ) )) # Int  |-> plain_letter)
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition decode_message_safety_wit_21 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : (seen = 0)) (PreH2 : (search_index >= training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "plain_letter" ) )) # Int  |-> plain_letter)
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition decode_message_safety_wit_22 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : (seen <> 0)) (PreH2 : (search_index >= training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "plain_letter" ) )) # Int  |-> plain_letter)
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ ((plain_letter + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (plain_letter + 1 )) ”
.

Definition decode_message_safety_wit_23 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : (seen <> 0)) (PreH2 : (search_index >= training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "plain_letter" ) )) # Int  |-> plain_letter)
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition decode_message_safety_wit_24 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z)  (PreH1 : (plain_letter > 90)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH13 : (65 <= plain_letter)) (PreH14 : (plain_letter <= 91)) (PreH15 : (CoveredPrefix plain_letters plain_letter )) (PreH16 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "plain_letter" ) )) # Int  |-> plain_letter)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition decode_message_safety_wit_25 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z)  (PreH1 : (position < message_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position <= message_size)) (PreH15 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH16 : (((@Zlength Z) (output_values)) = message_size)),
  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size output_values )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (65 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65) ”
.

Definition decode_message_safety_wit_26 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z)  (PreH1 : (position < message_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position <= message_size)) (PreH15 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH16 : (((@Zlength Z) (output_values)) = message_size)),
  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size output_values )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |-> 65)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition decode_message_safety_wit_27 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : ((Znth search_index cipher_letters 0) = (Znth position message_letters 0))) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ValidTraining cipher_letters plain_letters )) (PreH14 : (0 <= position)) (PreH15 : (position < message_size)) (PreH16 : (0 <= search_index)) (PreH17 : (search_index <= training_size)) (PreH18 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH19 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH20 : (((@Zlength Z) (output_values)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "candidate" ) )) # Int  |-> (Znth search_index plain_letters 0))
  **  (IntArray.full decoded message_size output_values )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
|--
  “ ((search_index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (search_index + 1 )) ”
.

Definition decode_message_safety_wit_28 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : ((Znth search_index cipher_letters 0) = (Znth position message_letters 0))) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ValidTraining cipher_letters plain_letters )) (PreH14 : (0 <= position)) (PreH15 : (position < message_size)) (PreH16 : (0 <= search_index)) (PreH17 : (search_index <= training_size)) (PreH18 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH19 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH20 : (((@Zlength Z) (output_values)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "candidate" ) )) # Int  |-> (Znth search_index plain_letters 0))
  **  (IntArray.full decoded message_size output_values )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition decode_message_safety_wit_29 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : ((Znth search_index cipher_letters 0) <> (Znth position message_letters 0))) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ValidTraining cipher_letters plain_letters )) (PreH14 : (0 <= position)) (PreH15 : (position < message_size)) (PreH16 : (0 <= search_index)) (PreH17 : (search_index <= training_size)) (PreH18 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH19 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH20 : (((@Zlength Z) (output_values)) = message_size)),
  (IntArray.full message message_size message_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full decoded message_size output_values )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
|--
  “ ((search_index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (search_index + 1 )) ”
.

Definition decode_message_safety_wit_30 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : ((Znth search_index cipher_letters 0) <> (Znth position message_letters 0))) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ValidTraining cipher_letters plain_letters )) (PreH14 : (0 <= position)) (PreH15 : (position < message_size)) (PreH16 : (0 <= search_index)) (PreH17 : (search_index <= training_size)) (PreH18 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH19 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH20 : (((@Zlength Z) (output_values)) = message_size)),
  (IntArray.full message message_size message_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full decoded message_size output_values )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition decode_message_safety_wit_31 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : (search_index >= training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position < message_size)) (PreH15 : (0 <= search_index)) (PreH16 : (search_index <= training_size)) (PreH17 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH18 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH19 : (((@Zlength Z) (output_values)) = message_size)),
  (IntArray.full decoded message_size ((@replace_Znth Z) (position) (candidate) (output_values)) )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition decode_message_safety_wit_32 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : (search_index >= training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position < message_size)) (PreH15 : (0 <= search_index)) (PreH16 : (search_index <= training_size)) (PreH17 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH18 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH19 : (((@Zlength Z) (output_values)) = message_size)),
  (IntArray.full decoded message_size ((@replace_Znth Z) (position) (candidate) (output_values)) )
  **  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition decode_message_safety_wit_33 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z)  (PreH1 : (position >= message_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position <= message_size)) (PreH15 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH16 : (((@Zlength Z) (output_values)) = message_size)),
  ((( &( "training_size" ) )) # Int  |-> training_size)
  **  ((( &( "message_size" ) )) # Int  |-> message_size)
  **  ((( &( "known_cipher" ) )) # Ptr  |-> known_cipher)
  **  ((( &( "known_plain" ) )) # Ptr  |-> known_plain)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "decoded" ) )) # Ptr  |-> decoded)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size output_values )
  **  ((( &( "training_index" ) )) # Int  |->_)
  **  ((( &( "earlier_index" ) )) # Int  |->_)
  **  ((( &( "plain_letter" ) )) # Int  |->_)
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition decode_message_entail_wit_1 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z)  (PreH1 : (1 <= training_size)) (PreH2 : (training_size <= 100)) (PreH3 : (1 <= message_size)) (PreH4 : (message_size <= 100)) (PreH5 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH6 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH7 : (((@Zlength Z) (message_letters)) = message_size)) (PreH8 : (((@Zlength Z) (original_output)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )),
  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= training_size) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters 0 ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z)  (PreH1 : (1 <= training_size)) (PreH2 : (training_size <= 100)) (PreH3 : (1 <= message_size)) (PreH4 : (message_size <= 100)) (PreH5 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH6 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH7 : (((@Zlength Z) (message_letters)) = message_size)) (PreH8 : (((@Zlength Z) (original_output)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )),
  TT && emp 
|--
  “ (ConsistentPrefix cipher_letters plain_letters 0 ) ”
  &&  emp
).

Definition decode_message_entail_wit_1_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z)  (PreH1 : (1 <= training_size)) (PreH2 : (training_size <= 100)) (PreH3 : (1 <= message_size)) (PreH4 : (message_size <= 100)) (PreH5 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH6 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH7 : (((@Zlength Z) (message_letters)) = message_size)) (PreH8 : (((@Zlength Z) (original_output)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )),
  (ConsistentPrefix cipher_letters plain_letters 0 )
.

Definition decode_message_entail_wit_2 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z)  (PreH1 : (training_index < training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index <= training_size)) (PreH14 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH15 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (0 <= training_index) ”
  &&  “ (training_index < training_size) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= training_index) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_index ) ”
  &&  “ (EarlierAgreement cipher_letters plain_letters training_index 0 ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (training_index: Z)  (PreH1 : (training_index < training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index <= training_size)) (PreH14 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH15 : (((@Zlength Z) (original_output)) = message_size)),
  TT && emp 
|--
  “ (EarlierAgreement cipher_letters plain_letters training_index 0 ) ”
  &&  emp
).

Definition decode_message_entail_wit_2_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (training_index: Z)  (PreH1 : (training_index < training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index <= training_size)) (PreH14 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH15 : (((@Zlength Z) (original_output)) = message_size)),
  (EarlierAgreement cipher_letters plain_letters training_index 0 )
.

Definition decode_message_entail_wit_3_1 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) = (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) = (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (0 <= training_index) ”
  &&  “ (training_index < training_size) ”
  &&  “ (0 <= (earlier_index + 1 )) ”
  &&  “ ((earlier_index + 1 ) <= training_index) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_index ) ”
  &&  “ (EarlierAgreement cipher_letters plain_letters training_index (earlier_index + 1 ) ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) = (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) = (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  TT && emp 
|--
  “ (EarlierAgreement cipher_letters plain_letters training_index (earlier_index + 1 ) ) ”
  &&  emp
).

Definition decode_message_entail_wit_3_1_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) = (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) = (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (EarlierAgreement cipher_letters plain_letters training_index (earlier_index + 1 ) )
.

Definition decode_message_entail_wit_3_2 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) <> (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) <> (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (0 <= training_index) ”
  &&  “ (training_index < training_size) ”
  &&  “ (0 <= (earlier_index + 1 )) ”
  &&  “ ((earlier_index + 1 ) <= training_index) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_index ) ”
  &&  “ (EarlierAgreement cipher_letters plain_letters training_index (earlier_index + 1 ) ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) <> (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) <> (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  TT && emp 
|--
  “ (EarlierAgreement cipher_letters plain_letters training_index (earlier_index + 1 ) ) ”
  &&  emp
).

Definition decode_message_entail_wit_3_2_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) <> (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) <> (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (EarlierAgreement cipher_letters plain_letters training_index (earlier_index + 1 ) )
.

Definition decode_message_entail_wit_4 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : (earlier_index >= training_index)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index < training_size)) (PreH14 : (0 <= earlier_index)) (PreH15 : (earlier_index <= training_index)) (PreH16 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH17 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH18 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "earlier_index" ) )) # Int  |-> earlier_index)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (0 <= (training_index + 1 )) ”
  &&  “ ((training_index + 1 ) <= training_size) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters (training_index + 1 ) ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "earlier_index" ) )) # Int  |->_)
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : (earlier_index >= training_index)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index < training_size)) (PreH14 : (0 <= earlier_index)) (PreH15 : (earlier_index <= training_index)) (PreH16 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH17 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH18 : (((@Zlength Z) (original_output)) = message_size)),
  TT && emp 
|--
  “ (ConsistentPrefix cipher_letters plain_letters (training_index + 1 ) ) ”
  &&  emp
).

Definition decode_message_entail_wit_4_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : (earlier_index >= training_index)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index < training_size)) (PreH14 : (0 <= earlier_index)) (PreH15 : (earlier_index <= training_index)) (PreH16 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH17 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH18 : (((@Zlength Z) (original_output)) = message_size)),
  (ConsistentPrefix cipher_letters plain_letters (training_index + 1 ) )
.

Definition decode_message_entail_wit_5 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z)  (PreH1 : (training_index >= training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index <= training_size)) (PreH14 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH15 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "training_index" ) )) # Int  |-> training_index)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_size ) ”
  &&  “ (65 <= 65) ”
  &&  “ (65 <= 91) ”
  &&  “ (CoveredPrefix plain_letters 65 ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "training_index" ) )) # Int  |->_)
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (training_index: Z)  (PreH1 : (training_index >= training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index <= training_size)) (PreH14 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH15 : (((@Zlength Z) (original_output)) = message_size)),
  TT && emp 
|--
  “ (CoveredPrefix plain_letters 65 ) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_size ) ”
  &&  emp
).

Definition decode_message_entail_wit_5_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (training_index: Z)  (PreH1 : (training_index >= training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index <= training_size)) (PreH14 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH15 : (((@Zlength Z) (original_output)) = message_size)),
  (CoveredPrefix plain_letters 65 )
.

Definition decode_message_entail_wit_5_split_goal_2 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (training_index: Z)  (PreH1 : (training_index >= training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index <= training_size)) (PreH14 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH15 : (((@Zlength Z) (original_output)) = message_size)),
  (ConsistentPrefix cipher_letters plain_letters training_size )
.

Definition decode_message_entail_wit_6 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z)  (PreH1 : (plain_letter <= 90)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH13 : (65 <= plain_letter)) (PreH14 : (plain_letter <= 91)) (PreH15 : (CoveredPrefix plain_letters plain_letter )) (PreH16 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_size ) ”
  &&  “ (65 <= plain_letter) ”
  &&  “ (plain_letter <= 90) ”
  &&  “ (CoveredPrefix plain_letters plain_letter ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= training_size) ”
  &&  “ (SeenLetter plain_letters plain_letter 0 0 ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (plain_letter: Z)  (PreH1 : (plain_letter <= 90)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH13 : (65 <= plain_letter)) (PreH14 : (plain_letter <= 91)) (PreH15 : (CoveredPrefix plain_letters plain_letter )) (PreH16 : (((@Zlength Z) (original_output)) = message_size)),
  TT && emp 
|--
  “ (SeenLetter plain_letters plain_letter 0 0 ) ”
  &&  emp
).

Definition decode_message_entail_wit_6_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (plain_letter: Z)  (PreH1 : (plain_letter <= 90)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH13 : (65 <= plain_letter)) (PreH14 : (plain_letter <= 91)) (PreH15 : (CoveredPrefix plain_letters plain_letter )) (PreH16 : (((@Zlength Z) (original_output)) = message_size)),
  (SeenLetter plain_letters plain_letter 0 0 )
.

Definition decode_message_entail_wit_7_1 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : ((Znth search_index plain_letters 0) = plain_letter)) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_size ) ”
  &&  “ (65 <= plain_letter) ”
  &&  “ (plain_letter <= 90) ”
  &&  “ (CoveredPrefix plain_letters plain_letter ) ”
  &&  “ (0 <= (search_index + 1 )) ”
  &&  “ ((search_index + 1 ) <= training_size) ”
  &&  “ (SeenLetter plain_letters plain_letter (search_index + 1 ) 1 ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : ((Znth search_index plain_letters 0) = plain_letter)) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  TT && emp 
|--
  “ (SeenLetter plain_letters plain_letter (search_index + 1 ) 1 ) ”
  &&  emp
).

Definition decode_message_entail_wit_7_1_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : ((Znth search_index plain_letters 0) = plain_letter)) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (SeenLetter plain_letters plain_letter (search_index + 1 ) 1 )
.

Definition decode_message_entail_wit_7_2 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : ((Znth search_index plain_letters 0) <> plain_letter)) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_size ) ”
  &&  “ (65 <= plain_letter) ”
  &&  “ (plain_letter <= 90) ”
  &&  “ (CoveredPrefix plain_letters plain_letter ) ”
  &&  “ (0 <= (search_index + 1 )) ”
  &&  “ ((search_index + 1 ) <= training_size) ”
  &&  “ (SeenLetter plain_letters plain_letter (search_index + 1 ) seen ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : ((Znth search_index plain_letters 0) <> plain_letter)) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  TT && emp 
|--
  “ (SeenLetter plain_letters plain_letter (search_index + 1 ) seen ) ”
  &&  emp
).

Definition decode_message_entail_wit_7_2_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : ((Znth search_index plain_letters 0) <> plain_letter)) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (SeenLetter plain_letters plain_letter (search_index + 1 ) seen )
.

Definition decode_message_entail_wit_8 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : (seen <> 0)) (PreH2 : (search_index >= training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_size ) ”
  &&  “ (65 <= (plain_letter + 1 )) ”
  &&  “ ((plain_letter + 1 ) <= 91) ”
  &&  “ (CoveredPrefix plain_letters (plain_letter + 1 ) ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |->_)
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : (seen <> 0)) (PreH2 : (search_index >= training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  TT && emp 
|--
  “ (CoveredPrefix plain_letters (plain_letter + 1 ) ) ”
  &&  emp
).

Definition decode_message_entail_wit_8_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : (seen <> 0)) (PreH2 : (search_index >= training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (CoveredPrefix plain_letters (plain_letter + 1 ) )
.

Definition decode_message_entail_wit_9 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z)  (PreH1 : (plain_letter > 90)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH13 : (65 <= plain_letter)) (PreH14 : (plain_letter <= 91)) (PreH15 : (CoveredPrefix plain_letters plain_letter )) (PreH16 : (((@Zlength Z) (original_output)) = message_size)),
  ((( &( "plain_letter" ) )) # Int  |-> plain_letter)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  EX (output_values: (@list Z)) ,
  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (ValidTraining cipher_letters plain_letters ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= message_size) ”
  &&  “ (DecodedPrefix cipher_letters plain_letters message_letters output_values 0 ) ”
  &&  “ (((@Zlength Z) (output_values)) = message_size) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size output_values )
  **  ((( &( "plain_letter" ) )) # Int  |->_)
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (plain_letter: Z)  (PreH1 : (plain_letter > 90)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH13 : (65 <= plain_letter)) (PreH14 : (plain_letter <= 91)) (PreH15 : (CoveredPrefix plain_letters plain_letter )) (PreH16 : (((@Zlength Z) (original_output)) = message_size)),
  TT && emp 
|--
  “ (DecodedPrefix cipher_letters plain_letters message_letters original_output 0 ) ”
  &&  “ (ValidTraining cipher_letters plain_letters ) ”
  &&  emp
).

Definition decode_message_entail_wit_9_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (plain_letter: Z)  (PreH1 : (plain_letter > 90)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH13 : (65 <= plain_letter)) (PreH14 : (plain_letter <= 91)) (PreH15 : (CoveredPrefix plain_letters plain_letter )) (PreH16 : (((@Zlength Z) (original_output)) = message_size)),
  (DecodedPrefix cipher_letters plain_letters message_letters original_output 0 )
.

Definition decode_message_entail_wit_9_split_goal_2 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (plain_letter: Z)  (PreH1 : (plain_letter > 90)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH13 : (65 <= plain_letter)) (PreH14 : (plain_letter <= 91)) (PreH15 : (CoveredPrefix plain_letters plain_letter )) (PreH16 : (((@Zlength Z) (original_output)) = message_size)),
  (ValidTraining cipher_letters plain_letters )
.

Definition decode_message_entail_wit_10 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z)  (PreH1 : (position < message_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position <= message_size)) (PreH15 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH16 : (((@Zlength Z) (output_values)) = message_size)),
  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size output_values )
|--
  EX (output_values_2: (@list Z)) ,
  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (ValidTraining cipher_letters plain_letters ) ”
  &&  “ (0 <= position) ”
  &&  “ (position < message_size) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= training_size) ”
  &&  “ (DecodedPrefix cipher_letters plain_letters message_letters output_values_2 position ) ”
  &&  “ (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) 0 65 ) ”
  &&  “ (((@Zlength Z) (output_values_2)) = message_size) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size output_values_2 )
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (output_values: (@list Z)) (position: Z)  (PreH1 : (position < message_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position <= message_size)) (PreH15 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH16 : (((@Zlength Z) (output_values)) = message_size)),
  TT && emp 
|--
  “ (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) 0 65 ) ”
  &&  emp
).

Definition decode_message_entail_wit_10_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (output_values: (@list Z)) (position: Z)  (PreH1 : (position < message_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position <= message_size)) (PreH15 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH16 : (((@Zlength Z) (output_values)) = message_size)),
  (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) 0 65 )
.

Definition decode_message_entail_wit_11_1 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : ((Znth search_index cipher_letters 0) = (Znth position message_letters 0))) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ValidTraining cipher_letters plain_letters )) (PreH14 : (0 <= position)) (PreH15 : (position < message_size)) (PreH16 : (0 <= search_index)) (PreH17 : (search_index <= training_size)) (PreH18 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH19 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH20 : (((@Zlength Z) (output_values)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full decoded message_size output_values )
|--
  EX (output_values_2: (@list Z)) ,
  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (ValidTraining cipher_letters plain_letters ) ”
  &&  “ (0 <= position) ”
  &&  “ (position < message_size) ”
  &&  “ (0 <= (search_index + 1 )) ”
  &&  “ ((search_index + 1 ) <= training_size) ”
  &&  “ (DecodedPrefix cipher_letters plain_letters message_letters output_values_2 position ) ”
  &&  “ (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) (search_index + 1 ) (Znth search_index plain_letters 0) ) ”
  &&  “ (((@Zlength Z) (output_values_2)) = message_size) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size output_values_2 )
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : ((Znth search_index cipher_letters 0) = (Znth position message_letters 0))) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ValidTraining cipher_letters plain_letters )) (PreH14 : (0 <= position)) (PreH15 : (position < message_size)) (PreH16 : (0 <= search_index)) (PreH17 : (search_index <= training_size)) (PreH18 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH19 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH20 : (((@Zlength Z) (output_values)) = message_size)),
  TT && emp 
|--
  “ (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) (search_index + 1 ) (Znth search_index plain_letters 0) ) ”
  &&  emp
).

Definition decode_message_entail_wit_11_1_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : ((Znth search_index cipher_letters 0) = (Znth position message_letters 0))) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ValidTraining cipher_letters plain_letters )) (PreH14 : (0 <= position)) (PreH15 : (position < message_size)) (PreH16 : (0 <= search_index)) (PreH17 : (search_index <= training_size)) (PreH18 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH19 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH20 : (((@Zlength Z) (output_values)) = message_size)),
  (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) (search_index + 1 ) (Znth search_index plain_letters 0) )
.

Definition decode_message_entail_wit_11_2 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : ((Znth search_index cipher_letters 0) <> (Znth position message_letters 0))) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ValidTraining cipher_letters plain_letters )) (PreH14 : (0 <= position)) (PreH15 : (position < message_size)) (PreH16 : (0 <= search_index)) (PreH17 : (search_index <= training_size)) (PreH18 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH19 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH20 : (((@Zlength Z) (output_values)) = message_size)),
  (IntArray.full message message_size message_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full decoded message_size output_values )
|--
  EX (output_values_2: (@list Z)) ,
  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (ValidTraining cipher_letters plain_letters ) ”
  &&  “ (0 <= position) ”
  &&  “ (position < message_size) ”
  &&  “ (0 <= (search_index + 1 )) ”
  &&  “ ((search_index + 1 ) <= training_size) ”
  &&  “ (DecodedPrefix cipher_letters plain_letters message_letters output_values_2 position ) ”
  &&  “ (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) (search_index + 1 ) candidate ) ”
  &&  “ (((@Zlength Z) (output_values_2)) = message_size) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size output_values_2 )
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : ((Znth search_index cipher_letters 0) <> (Znth position message_letters 0))) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ValidTraining cipher_letters plain_letters )) (PreH14 : (0 <= position)) (PreH15 : (position < message_size)) (PreH16 : (0 <= search_index)) (PreH17 : (search_index <= training_size)) (PreH18 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH19 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH20 : (((@Zlength Z) (output_values)) = message_size)),
  TT && emp 
|--
  “ (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) (search_index + 1 ) candidate ) ”
  &&  emp
).

Definition decode_message_entail_wit_11_2_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : ((Znth search_index cipher_letters 0) <> (Znth position message_letters 0))) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ValidTraining cipher_letters plain_letters )) (PreH14 : (0 <= position)) (PreH15 : (position < message_size)) (PreH16 : (0 <= search_index)) (PreH17 : (search_index <= training_size)) (PreH18 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH19 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH20 : (((@Zlength Z) (output_values)) = message_size)),
  (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) (search_index + 1 ) candidate )
.

Definition decode_message_entail_wit_12 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : (search_index >= training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position < message_size)) (PreH15 : (0 <= search_index)) (PreH16 : (search_index <= training_size)) (PreH17 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH18 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH19 : (((@Zlength Z) (output_values)) = message_size)),
  (IntArray.full decoded message_size ((@replace_Znth Z) (position) (candidate) (output_values)) )
  **  ((( &( "search_index" ) )) # Int  |-> search_index)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
|--
  EX (output_values_2: (@list Z)) ,
  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (ValidTraining cipher_letters plain_letters ) ”
  &&  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= message_size) ”
  &&  “ (DecodedPrefix cipher_letters plain_letters message_letters output_values_2 (position + 1 ) ) ”
  &&  “ (((@Zlength Z) (output_values_2)) = message_size) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size output_values_2 )
  **  ((( &( "search_index" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |->_)
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : (search_index >= training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position < message_size)) (PreH15 : (0 <= search_index)) (PreH16 : (search_index <= training_size)) (PreH17 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH18 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH19 : (((@Zlength Z) (output_values)) = message_size)),
  TT && emp 
|--
  “ (((@Zlength Z) (((@replace_Znth Z) (position) (candidate) (output_values)))) = message_size) ”
  &&  “ (DecodedPrefix cipher_letters plain_letters message_letters ((@replace_Znth Z) (position) (candidate) (output_values)) (position + 1 ) ) ”
  &&  emp
).

Definition decode_message_entail_wit_12_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : (search_index >= training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position < message_size)) (PreH15 : (0 <= search_index)) (PreH16 : (search_index <= training_size)) (PreH17 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH18 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH19 : (((@Zlength Z) (output_values)) = message_size)),
  (((@Zlength Z) (((@replace_Znth Z) (position) (candidate) (output_values)))) = message_size)
.

Definition decode_message_entail_wit_12_split_goal_2 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : (search_index >= training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position < message_size)) (PreH15 : (0 <= search_index)) (PreH16 : (search_index <= training_size)) (PreH17 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH18 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH19 : (((@Zlength Z) (output_values)) = message_size)),
  (DecodedPrefix cipher_letters plain_letters message_letters ((@replace_Znth Z) (position) (candidate) (output_values)) (position + 1 ) )
.

Definition decode_message_return_wit_1 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z)  (PreH1 : (position >= message_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position <= message_size)) (PreH15 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH16 : (((@Zlength Z) (output_values)) = message_size)),
  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size output_values )
|--
  EX (output_values_2: (@list Z)) ,
  “ (1 = 1) ”
  &&  “ (ValidTraining cipher_letters plain_letters ) ”
  &&  “ (((@Zlength Z) (output_values_2)) = message_size) ”
  &&  “ (DecodedPrefix cipher_letters plain_letters message_letters output_values_2 message_size ) ”
  &&  (IntArray.full decoded message_size output_values_2 )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (output_values: (@list Z)) (position: Z)  (PreH1 : (position >= message_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position <= message_size)) (PreH15 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH16 : (((@Zlength Z) (output_values)) = message_size)),
  TT && emp 
|--
  “ (DecodedPrefix cipher_letters plain_letters message_letters output_values message_size ) ”
  &&  emp
).

Definition decode_message_return_wit_1_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (output_values: (@list Z)) (position: Z)  (PreH1 : (position >= message_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position <= message_size)) (PreH15 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH16 : (((@Zlength Z) (output_values)) = message_size)),
  (DecodedPrefix cipher_letters plain_letters message_letters output_values message_size )
.

Definition decode_message_return_wit_2 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : (seen = 0)) (PreH2 : (search_index >= training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (0 = 0) ”
  &&  “ ~((ValidTraining cipher_letters plain_letters )) ”
  &&  (IntArray.full decoded message_size original_output )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : (seen = 0)) (PreH2 : (search_index >= training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  TT && emp 
|--
  “ ~((ValidTraining cipher_letters plain_letters )) ”
  &&  emp
).

Definition decode_message_return_wit_2_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : (seen = 0)) (PreH2 : (search_index >= training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH14 : (65 <= plain_letter)) (PreH15 : (plain_letter <= 90)) (PreH16 : (CoveredPrefix plain_letters plain_letter )) (PreH17 : (0 <= search_index)) (PreH18 : (search_index <= training_size)) (PreH19 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  ~((ValidTraining cipher_letters plain_letters ))
.

Definition decode_message_return_wit_3 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) = (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) <> (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (0 = 0) ”
  &&  “ ~((ValidTraining cipher_letters plain_letters )) ”
  &&  (IntArray.full decoded message_size original_output )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) = (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) <> (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  TT && emp 
|--
  “ ~((ValidTraining cipher_letters plain_letters )) ”
  &&  emp
).

Definition decode_message_return_wit_3_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) = (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) <> (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  ~((ValidTraining cipher_letters plain_letters ))
.

Definition decode_message_return_wit_4 :=
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) <> (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) = (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (0 = 0) ”
  &&  “ ~((ValidTraining cipher_letters plain_letters )) ”
  &&  (IntArray.full decoded message_size original_output )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
) \/
(
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) <> (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) = (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  TT && emp 
|--
  “ ~((ValidTraining cipher_letters plain_letters )) ”
  &&  emp
).

Definition decode_message_return_wit_4_split_goal_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index plain_letters 0) <> (Znth earlier_index plain_letters 0))) (PreH2 : ((Znth training_index cipher_letters 0) = (Znth earlier_index cipher_letters 0))) (PreH3 : (earlier_index < training_index)) (PreH4 : (1 <= training_size)) (PreH5 : (training_size <= 100)) (PreH6 : (1 <= message_size)) (PreH7 : (message_size <= 100)) (PreH8 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH9 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH10 : (((@Zlength Z) (message_letters)) = message_size)) (PreH11 : (Uppercase cipher_letters )) (PreH12 : (Uppercase plain_letters )) (PreH13 : (Uppercase message_letters )) (PreH14 : (0 <= training_index)) (PreH15 : (training_index < training_size)) (PreH16 : (0 <= earlier_index)) (PreH17 : (earlier_index <= training_index)) (PreH18 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH19 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH20 : (((@Zlength Z) (original_output)) = message_size)),
  ~((ValidTraining cipher_letters plain_letters ))
.

Definition decode_message_partial_solve_wit_1 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : (earlier_index < training_index)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index < training_size)) (PreH14 : (0 <= earlier_index)) (PreH15 : (earlier_index <= training_index)) (PreH16 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH17 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH18 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (earlier_index < training_index) ”
  &&  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (0 <= training_index) ”
  &&  “ (training_index < training_size) ”
  &&  “ (0 <= earlier_index) ”
  &&  “ (earlier_index <= training_index) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_index ) ”
  &&  “ (EarlierAgreement cipher_letters plain_letters training_index earlier_index ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (((known_cipher + (training_index * sizeof(INT)))) # Int  |-> (Znth training_index cipher_letters 0))
  **  (IntArray.missing_i known_cipher training_index 0 training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
.

Definition decode_message_partial_solve_wit_2 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : (earlier_index < training_index)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (0 <= training_index)) (PreH13 : (training_index < training_size)) (PreH14 : (0 <= earlier_index)) (PreH15 : (earlier_index <= training_index)) (PreH16 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH17 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH18 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (earlier_index < training_index) ”
  &&  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (0 <= training_index) ”
  &&  “ (training_index < training_size) ”
  &&  “ (0 <= earlier_index) ”
  &&  “ (earlier_index <= training_index) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_index ) ”
  &&  “ (EarlierAgreement cipher_letters plain_letters training_index earlier_index ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (((known_cipher + (earlier_index * sizeof(INT)))) # Int  |-> (Znth earlier_index cipher_letters 0))
  **  (IntArray.missing_i known_cipher earlier_index 0 training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
.

Definition decode_message_partial_solve_wit_3 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index cipher_letters 0) = (Znth earlier_index cipher_letters 0))) (PreH2 : (earlier_index < training_index)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (0 <= training_index)) (PreH14 : (training_index < training_size)) (PreH15 : (0 <= earlier_index)) (PreH16 : (earlier_index <= training_index)) (PreH17 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH18 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH19 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ ((Znth training_index cipher_letters 0) = (Znth earlier_index cipher_letters 0)) ”
  &&  “ (earlier_index < training_index) ”
  &&  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (0 <= training_index) ”
  &&  “ (training_index < training_size) ”
  &&  “ (0 <= earlier_index) ”
  &&  “ (earlier_index <= training_index) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_index ) ”
  &&  “ (EarlierAgreement cipher_letters plain_letters training_index earlier_index ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (((known_plain + (training_index * sizeof(INT)))) # Int  |-> (Znth training_index plain_letters 0))
  **  (IntArray.missing_i known_plain training_index 0 training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
.

Definition decode_message_partial_solve_wit_4 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index cipher_letters 0) = (Znth earlier_index cipher_letters 0))) (PreH2 : (earlier_index < training_index)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (0 <= training_index)) (PreH14 : (training_index < training_size)) (PreH15 : (0 <= earlier_index)) (PreH16 : (earlier_index <= training_index)) (PreH17 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH18 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH19 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ ((Znth training_index cipher_letters 0) = (Znth earlier_index cipher_letters 0)) ”
  &&  “ (earlier_index < training_index) ”
  &&  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (0 <= training_index) ”
  &&  “ (training_index < training_size) ”
  &&  “ (0 <= earlier_index) ”
  &&  “ (earlier_index <= training_index) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_index ) ”
  &&  “ (EarlierAgreement cipher_letters plain_letters training_index earlier_index ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (((known_plain + (earlier_index * sizeof(INT)))) # Int  |-> (Znth earlier_index plain_letters 0))
  **  (IntArray.missing_i known_plain earlier_index 0 training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
.

Definition decode_message_partial_solve_wit_5 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index cipher_letters 0) <> (Znth earlier_index cipher_letters 0))) (PreH2 : (earlier_index < training_index)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (0 <= training_index)) (PreH14 : (training_index < training_size)) (PreH15 : (0 <= earlier_index)) (PreH16 : (earlier_index <= training_index)) (PreH17 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH18 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH19 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ ((Znth training_index cipher_letters 0) <> (Znth earlier_index cipher_letters 0)) ”
  &&  “ (earlier_index < training_index) ”
  &&  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (0 <= training_index) ”
  &&  “ (training_index < training_size) ”
  &&  “ (0 <= earlier_index) ”
  &&  “ (earlier_index <= training_index) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_index ) ”
  &&  “ (EarlierAgreement cipher_letters plain_letters training_index earlier_index ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (((known_plain + (training_index * sizeof(INT)))) # Int  |-> (Znth training_index plain_letters 0))
  **  (IntArray.missing_i known_plain training_index 0 training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
.

Definition decode_message_partial_solve_wit_6 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (training_index: Z) (earlier_index: Z)  (PreH1 : ((Znth training_index cipher_letters 0) <> (Znth earlier_index cipher_letters 0))) (PreH2 : (earlier_index < training_index)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (0 <= training_index)) (PreH14 : (training_index < training_size)) (PreH15 : (0 <= earlier_index)) (PreH16 : (earlier_index <= training_index)) (PreH17 : (ConsistentPrefix cipher_letters plain_letters training_index )) (PreH18 : (EarlierAgreement cipher_letters plain_letters training_index earlier_index )) (PreH19 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ ((Znth training_index cipher_letters 0) <> (Znth earlier_index cipher_letters 0)) ”
  &&  “ (earlier_index < training_index) ”
  &&  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (0 <= training_index) ”
  &&  “ (training_index < training_size) ”
  &&  “ (0 <= earlier_index) ”
  &&  “ (earlier_index <= training_index) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_index ) ”
  &&  “ (EarlierAgreement cipher_letters plain_letters training_index earlier_index ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (((known_plain + (earlier_index * sizeof(INT)))) # Int  |-> (Znth earlier_index plain_letters 0))
  **  (IntArray.missing_i known_plain earlier_index 0 training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
.

Definition decode_message_partial_solve_wit_7 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (original_output: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (plain_letter: Z) (search_index: Z) (seen: Z)  (PreH1 : (search_index < training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ConsistentPrefix cipher_letters plain_letters training_size )) (PreH13 : (65 <= plain_letter)) (PreH14 : (plain_letter <= 90)) (PreH15 : (CoveredPrefix plain_letters plain_letter )) (PreH16 : (0 <= search_index)) (PreH17 : (search_index <= training_size)) (PreH18 : (SeenLetter plain_letters plain_letter search_index seen )) (PreH19 : (((@Zlength Z) (original_output)) = message_size)),
  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
|--
  “ (search_index < training_size) ”
  &&  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (ConsistentPrefix cipher_letters plain_letters training_size ) ”
  &&  “ (65 <= plain_letter) ”
  &&  “ (plain_letter <= 90) ”
  &&  “ (CoveredPrefix plain_letters plain_letter ) ”
  &&  “ (0 <= search_index) ”
  &&  “ (search_index <= training_size) ”
  &&  “ (SeenLetter plain_letters plain_letter search_index seen ) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  (((known_plain + (search_index * sizeof(INT)))) # Int  |-> (Znth search_index plain_letters 0))
  **  (IntArray.missing_i known_plain search_index 0 training_size plain_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )
.

Definition decode_message_partial_solve_wit_8 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : (search_index < training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position < message_size)) (PreH15 : (0 <= search_index)) (PreH16 : (search_index <= training_size)) (PreH17 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH18 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH19 : (((@Zlength Z) (output_values)) = message_size)),
  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size output_values )
|--
  “ (search_index < training_size) ”
  &&  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (ValidTraining cipher_letters plain_letters ) ”
  &&  “ (0 <= position) ”
  &&  “ (position < message_size) ”
  &&  “ (0 <= search_index) ”
  &&  “ (search_index <= training_size) ”
  &&  “ (DecodedPrefix cipher_letters plain_letters message_letters output_values position ) ”
  &&  “ (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate ) ”
  &&  “ (((@Zlength Z) (output_values)) = message_size) ”
  &&  (((known_cipher + (search_index * sizeof(INT)))) # Int  |-> (Znth search_index cipher_letters 0))
  **  (IntArray.missing_i known_cipher search_index 0 training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size output_values )
.

Definition decode_message_partial_solve_wit_9 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : (search_index < training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position < message_size)) (PreH15 : (0 <= search_index)) (PreH16 : (search_index <= training_size)) (PreH17 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH18 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH19 : (((@Zlength Z) (output_values)) = message_size)),
  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size output_values )
|--
  “ (search_index < training_size) ”
  &&  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (ValidTraining cipher_letters plain_letters ) ”
  &&  “ (0 <= position) ”
  &&  “ (position < message_size) ”
  &&  “ (0 <= search_index) ”
  &&  “ (search_index <= training_size) ”
  &&  “ (DecodedPrefix cipher_letters plain_letters message_letters output_values position ) ”
  &&  “ (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate ) ”
  &&  “ (((@Zlength Z) (output_values)) = message_size) ”
  &&  (((message + (position * sizeof(INT)))) # Int  |-> (Znth position message_letters 0))
  **  (IntArray.missing_i message position 0 message_size message_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full decoded message_size output_values )
.

Definition decode_message_partial_solve_wit_10 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : ((Znth search_index cipher_letters 0) = (Znth position message_letters 0))) (PreH2 : (search_index < training_size)) (PreH3 : (1 <= training_size)) (PreH4 : (training_size <= 100)) (PreH5 : (1 <= message_size)) (PreH6 : (message_size <= 100)) (PreH7 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH8 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH9 : (((@Zlength Z) (message_letters)) = message_size)) (PreH10 : (Uppercase cipher_letters )) (PreH11 : (Uppercase plain_letters )) (PreH12 : (Uppercase message_letters )) (PreH13 : (ValidTraining cipher_letters plain_letters )) (PreH14 : (0 <= position)) (PreH15 : (position < message_size)) (PreH16 : (0 <= search_index)) (PreH17 : (search_index <= training_size)) (PreH18 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH19 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH20 : (((@Zlength Z) (output_values)) = message_size)),
  (IntArray.full message message_size message_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full decoded message_size output_values )
|--
  “ ((Znth search_index cipher_letters 0) = (Znth position message_letters 0)) ”
  &&  “ (search_index < training_size) ”
  &&  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (ValidTraining cipher_letters plain_letters ) ”
  &&  “ (0 <= position) ”
  &&  “ (position < message_size) ”
  &&  “ (0 <= search_index) ”
  &&  “ (search_index <= training_size) ”
  &&  “ (DecodedPrefix cipher_letters plain_letters message_letters output_values position ) ”
  &&  “ (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate ) ”
  &&  “ (((@Zlength Z) (output_values)) = message_size) ”
  &&  (((known_plain + (search_index * sizeof(INT)))) # Int  |-> (Znth search_index plain_letters 0))
  **  (IntArray.missing_i known_plain search_index 0 training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full decoded message_size output_values )
.

Definition decode_message_partial_solve_wit_11 :=
forall (cipher_letters: (@list Z)) (plain_letters: (@list Z)) (message_letters: (@list Z)) (training_size: Z) (message_size: Z) (known_cipher: Z) (known_plain: Z) (message: Z) (decoded: Z) (output_values: (@list Z)) (position: Z) (search_index: Z) (candidate: Z)  (PreH1 : (search_index >= training_size)) (PreH2 : (1 <= training_size)) (PreH3 : (training_size <= 100)) (PreH4 : (1 <= message_size)) (PreH5 : (message_size <= 100)) (PreH6 : (((@Zlength Z) (cipher_letters)) = training_size)) (PreH7 : (((@Zlength Z) (plain_letters)) = training_size)) (PreH8 : (((@Zlength Z) (message_letters)) = message_size)) (PreH9 : (Uppercase cipher_letters )) (PreH10 : (Uppercase plain_letters )) (PreH11 : (Uppercase message_letters )) (PreH12 : (ValidTraining cipher_letters plain_letters )) (PreH13 : (0 <= position)) (PreH14 : (position < message_size)) (PreH15 : (0 <= search_index)) (PreH16 : (search_index <= training_size)) (PreH17 : (DecodedPrefix cipher_letters plain_letters message_letters output_values position )) (PreH18 : (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate )) (PreH19 : (((@Zlength Z) (output_values)) = message_size)),
  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size output_values )
|--
  “ (search_index >= training_size) ”
  &&  “ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  “ (ValidTraining cipher_letters plain_letters ) ”
  &&  “ (0 <= position) ”
  &&  “ (position < message_size) ”
  &&  “ (0 <= search_index) ”
  &&  “ (search_index <= training_size) ”
  &&  “ (DecodedPrefix cipher_letters plain_letters message_letters output_values position ) ”
  &&  “ (CandidatePrefix cipher_letters plain_letters ((@Znth Z) (position) (message_letters) (0)) search_index candidate ) ”
  &&  “ (((@Zlength Z) (output_values)) = message_size) ”
  &&  (((decoded + (position * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i decoded position 0 message_size output_values )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
.

Module Type VC_Correct.


Axiom proof_of_decode_message_safety_wit_1 : decode_message_safety_wit_1.
Axiom proof_of_decode_message_safety_wit_2 : decode_message_safety_wit_2.
Axiom proof_of_decode_message_safety_wit_3 : decode_message_safety_wit_3.
Axiom proof_of_decode_message_safety_wit_4 : decode_message_safety_wit_4.
Axiom proof_of_decode_message_safety_wit_5 : decode_message_safety_wit_5.
Axiom proof_of_decode_message_safety_wit_6 : decode_message_safety_wit_6.
Axiom proof_of_decode_message_safety_wit_7 : decode_message_safety_wit_7.
Axiom proof_of_decode_message_safety_wit_8 : decode_message_safety_wit_8.
Axiom proof_of_decode_message_safety_wit_9 : decode_message_safety_wit_9.
Axiom proof_of_decode_message_safety_wit_10 : decode_message_safety_wit_10.
Axiom proof_of_decode_message_safety_wit_11 : decode_message_safety_wit_11.
Axiom proof_of_decode_message_safety_wit_12 : decode_message_safety_wit_12.
Axiom proof_of_decode_message_safety_wit_13 : decode_message_safety_wit_13.
Axiom proof_of_decode_message_safety_wit_14 : decode_message_safety_wit_14.
Axiom proof_of_decode_message_safety_wit_15 : decode_message_safety_wit_15.
Axiom proof_of_decode_message_safety_wit_16 : decode_message_safety_wit_16.
Axiom proof_of_decode_message_safety_wit_17 : decode_message_safety_wit_17.
Axiom proof_of_decode_message_safety_wit_18 : decode_message_safety_wit_18.
Axiom proof_of_decode_message_safety_wit_19 : decode_message_safety_wit_19.
Axiom proof_of_decode_message_safety_wit_20 : decode_message_safety_wit_20.
Axiom proof_of_decode_message_safety_wit_21 : decode_message_safety_wit_21.
Axiom proof_of_decode_message_safety_wit_22 : decode_message_safety_wit_22.
Axiom proof_of_decode_message_safety_wit_23 : decode_message_safety_wit_23.
Axiom proof_of_decode_message_safety_wit_24 : decode_message_safety_wit_24.
Axiom proof_of_decode_message_safety_wit_25 : decode_message_safety_wit_25.
Axiom proof_of_decode_message_safety_wit_26 : decode_message_safety_wit_26.
Axiom proof_of_decode_message_safety_wit_27 : decode_message_safety_wit_27.
Axiom proof_of_decode_message_safety_wit_28 : decode_message_safety_wit_28.
Axiom proof_of_decode_message_safety_wit_29 : decode_message_safety_wit_29.
Axiom proof_of_decode_message_safety_wit_30 : decode_message_safety_wit_30.
Axiom proof_of_decode_message_safety_wit_31 : decode_message_safety_wit_31.
Axiom proof_of_decode_message_safety_wit_32 : decode_message_safety_wit_32.
Axiom proof_of_decode_message_safety_wit_33 : decode_message_safety_wit_33.
Axiom proof_of_decode_message_entail_wit_1 : decode_message_entail_wit_1.
Axiom proof_of_decode_message_entail_wit_2 : decode_message_entail_wit_2.
Axiom proof_of_decode_message_entail_wit_3_1 : decode_message_entail_wit_3_1.
Axiom proof_of_decode_message_entail_wit_3_2 : decode_message_entail_wit_3_2.
Axiom proof_of_decode_message_entail_wit_4 : decode_message_entail_wit_4.
Axiom proof_of_decode_message_entail_wit_5 : decode_message_entail_wit_5.
Axiom proof_of_decode_message_entail_wit_6 : decode_message_entail_wit_6.
Axiom proof_of_decode_message_entail_wit_7_1 : decode_message_entail_wit_7_1.
Axiom proof_of_decode_message_entail_wit_7_2 : decode_message_entail_wit_7_2.
Axiom proof_of_decode_message_entail_wit_8 : decode_message_entail_wit_8.
Axiom proof_of_decode_message_entail_wit_9 : decode_message_entail_wit_9.
Axiom proof_of_decode_message_entail_wit_10 : decode_message_entail_wit_10.
Axiom proof_of_decode_message_entail_wit_11_1 : decode_message_entail_wit_11_1.
Axiom proof_of_decode_message_entail_wit_11_2 : decode_message_entail_wit_11_2.
Axiom proof_of_decode_message_entail_wit_12 : decode_message_entail_wit_12.
Axiom proof_of_decode_message_return_wit_1 : decode_message_return_wit_1.
Axiom proof_of_decode_message_return_wit_2 : decode_message_return_wit_2.
Axiom proof_of_decode_message_return_wit_3 : decode_message_return_wit_3.
Axiom proof_of_decode_message_return_wit_4 : decode_message_return_wit_4.
Axiom proof_of_decode_message_partial_solve_wit_1 : decode_message_partial_solve_wit_1.
Axiom proof_of_decode_message_partial_solve_wit_2 : decode_message_partial_solve_wit_2.
Axiom proof_of_decode_message_partial_solve_wit_3 : decode_message_partial_solve_wit_3.
Axiom proof_of_decode_message_partial_solve_wit_4 : decode_message_partial_solve_wit_4.
Axiom proof_of_decode_message_partial_solve_wit_5 : decode_message_partial_solve_wit_5.
Axiom proof_of_decode_message_partial_solve_wit_6 : decode_message_partial_solve_wit_6.
Axiom proof_of_decode_message_partial_solve_wit_7 : decode_message_partial_solve_wit_7.
Axiom proof_of_decode_message_partial_solve_wit_8 : decode_message_partial_solve_wit_8.
Axiom proof_of_decode_message_partial_solve_wit_9 : decode_message_partial_solve_wit_9.
Axiom proof_of_decode_message_partial_solve_wit_10 : decode_message_partial_solve_wit_10.
Axiom proof_of_decode_message_partial_solve_wit_11 : decode_message_partial_solve_wit_11.

End VC_Correct.
