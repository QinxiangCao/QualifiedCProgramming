From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1092 Require Import P1092_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1092 Require Import P1092_c_program_spec.
Import P1092_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1092.P1092_lib.
Local Open Scope sac_scope.

(*----- Function assign_addend -----*)

Definition assign_addend_safety_wit_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 26)) (PreH3 : (0 <= column)) (PreH4 : (column < n)) (PreH5 : (0 <= carry)) (PreH6 : (carry <= 1)) (PreH7 : (0 <= row)) (PreH8 : (row <= 2)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH10 : (AlphameticAllLetters n board )) (PreH11 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH12 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH13 : (AlphameticUsed n partial flags )) (PreH14 : (AlphameticProgress n board column row carry partial )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition assign_addend_safety_wit_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 26)) (PreH3 : (0 <= column)) (PreH4 : (column < n)) (PreH5 : (0 <= carry)) (PreH6 : (carry <= 1)) (PreH7 : (0 <= row)) (PreH8 : (row < 2)) (PreH9 : (0 <= letter)) (PreH10 : (letter < n)) (PreH11 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH13 : (AlphameticAllLetters n board )) (PreH14 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH15 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH16 : (AlphameticUsed n partial flags )) (PreH17 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition assign_addend_safety_wit_3 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth letter partial 0) >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH14 : (AlphameticAllLetters n board )) (PreH15 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH16 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH17 : (AlphameticUsed n partial flags )) (PreH18 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ ((row + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + 1 )) ”
.

Definition assign_addend_safety_wit_4 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth letter partial 0) >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH14 : (AlphameticAllLetters n board )) (PreH15 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH16 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH17 : (AlphameticUsed n partial flags )) (PreH18 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition assign_addend_safety_wit_5 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth letter partial 0) < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH14 : (AlphameticAllLetters n board )) (PreH15 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH16 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH17 : (AlphameticUsed n partial flags )) (PreH18 : (AlphameticProgress n board column row carry partial )),
  ((( &( "digit" ) )) # Int  |->_)
  **  (IntArray.full digits n partial )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition assign_addend_safety_wit_6 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth letter partial 0) < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH14 : (AlphameticAllLetters n board )) (PreH15 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH16 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH17 : (AlphameticUsed n partial flags )) (PreH18 : (AlphameticProgress n board column row carry partial )),
  ((( &( "digit" ) )) # Int  |->_)
  **  (IntArray.full digits n partial )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition assign_addend_safety_wit_7 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 26)) (PreH3 : (0 <= column)) (PreH4 : (column < n)) (PreH5 : (0 <= carry)) (PreH6 : (carry <= 1)) (PreH7 : (0 <= row)) (PreH8 : (row < 2)) (PreH9 : (0 <= letter)) (PreH10 : (letter < n)) (PreH11 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH12 : ((-1) <= digit)) (PreH13 : (digit < n)) (PreH14 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH16 : (AlphameticAllLetters n board )) (PreH17 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH18 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH19 : (AlphameticUsed n partial flags )) (PreH20 : (AlphameticProgress n board column row carry partial )) (PreH21 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition assign_addend_safety_wit_8 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : ((-1) <= digit)) (PreH14 : (digit < n)) (PreH15 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH17 : (AlphameticAllLetters n board )) (PreH18 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH19 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH20 : (AlphameticUsed n partial flags )) (PreH21 : (AlphameticProgress n board column row carry partial )) (PreH22 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full used n flags )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition assign_addend_safety_wit_9 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth digit flags 0) = 0)) (PreH2 : (digit >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : (0 <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : (0 <= row)) (PreH10 : (row < 2)) (PreH11 : (0 <= letter)) (PreH12 : (letter < n)) (PreH13 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH14 : ((-1) <= digit)) (PreH15 : (digit < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH18 : (AlphameticAllLetters n board )) (PreH19 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH20 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH21 : (AlphameticUsed n partial flags )) (PreH22 : (AlphameticProgress n board column row carry partial )) (PreH23 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n flags )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full letters 3 26 board )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition assign_addend_safety_wit_10 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth digit flags 0) = 0)) (PreH2 : (digit >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : (0 <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : (0 <= row)) (PreH10 : (row < 2)) (PreH11 : (0 <= letter)) (PreH12 : (letter < n)) (PreH13 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH14 : ((-1) <= digit)) (PreH15 : (digit < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH18 : (AlphameticAllLetters n board )) (PreH19 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH20 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH21 : (AlphameticUsed n partial flags )) (PreH22 : (AlphameticProgress n board column row carry partial )) (PreH23 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full letters 3 26 board )
|--
  “ ((row + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + 1 )) ”
.

Definition assign_addend_safety_wit_11 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth digit flags 0) = 0)) (PreH2 : (digit >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : (0 <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : (0 <= row)) (PreH10 : (row < 2)) (PreH11 : (0 <= letter)) (PreH12 : (letter < n)) (PreH13 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH14 : ((-1) <= digit)) (PreH15 : (digit < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH18 : (AlphameticAllLetters n board )) (PreH19 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH20 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH21 : (AlphameticUsed n partial flags )) (PreH22 : (AlphameticProgress n board column row carry partial )) (PreH23 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full letters 3 26 board )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition assign_addend_safety_wit_12 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final )) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval = 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ False ”
.

Definition assign_addend_safety_wit_13 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval <> 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ False ”
.

Definition assign_addend_safety_wit_14 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final )) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval <> 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition assign_addend_safety_wit_15 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval = 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition assign_addend_safety_wit_16 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval = 0)),
  (IntArray.full used n ((@replace_Znth Z) (digit) (0) (((@replace_Znth Z) (digit) (1) (flags)))) )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition assign_addend_safety_wit_17 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval = 0)),
  (IntArray.full used n ((@replace_Znth Z) (digit) (0) (((@replace_Znth Z) (digit) (1) (flags)))) )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition assign_addend_safety_wit_18 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval = 0)),
  (IntArray.full digits n ((@replace_Znth Z) (letter) ((-1)) (((@replace_Znth Z) (letter) (digit) (partial)))) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (0) (((@replace_Znth Z) (digit) (1) (flags)))) )
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ ((digit - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (digit - 1 )) ”
.

Definition assign_addend_safety_wit_19 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval = 0)),
  (IntArray.full digits n ((@replace_Znth Z) (letter) ((-1)) (((@replace_Znth Z) (letter) (digit) (partial)))) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (0) (((@replace_Znth Z) (digit) (1) (flags)))) )
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition assign_addend_safety_wit_20 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth digit flags 0) <> 0)) (PreH2 : (digit >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : (0 <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : (0 <= row)) (PreH10 : (row < 2)) (PreH11 : (0 <= letter)) (PreH12 : (letter < n)) (PreH13 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH14 : ((-1) <= digit)) (PreH15 : (digit < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH18 : (AlphameticAllLetters n board )) (PreH19 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH20 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH21 : (AlphameticUsed n partial flags )) (PreH22 : (AlphameticProgress n board column row carry partial )) (PreH23 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full used n flags )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
|--
  “ ((digit - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (digit - 1 )) ”
.

Definition assign_addend_safety_wit_21 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth digit flags 0) <> 0)) (PreH2 : (digit >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : (0 <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : (0 <= row)) (PreH10 : (row < 2)) (PreH11 : (0 <= letter)) (PreH12 : (letter < n)) (PreH13 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH14 : ((-1) <= digit)) (PreH15 : (digit < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH18 : (AlphameticAllLetters n board )) (PreH19 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH20 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH21 : (AlphameticUsed n partial flags )) (PreH22 : (AlphameticProgress n board column row carry partial )) (PreH23 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full used n flags )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition assign_addend_safety_wit_22 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : ((-1) <= digit)) (PreH14 : (digit < n)) (PreH15 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH17 : (AlphameticAllLetters n board )) (PreH18 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH19 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH20 : (AlphameticUsed n partial flags )) (PreH21 : (AlphameticProgress n board column row carry partial )) (PreH22 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition assign_addend_safety_wit_23 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row <= 2)) (PreH20 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH21 : (AlphameticAllLetters n board )) (PreH22 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH23 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH24 : (AlphameticUsed n partial flags )) (PreH25 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray.full used n flags )
|--
  “ ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry )) ”
.

Definition assign_addend_safety_wit_24 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row <= 2)) (PreH20 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH21 : (AlphameticAllLetters n board )) (PreH22 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH23 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH24 : (AlphameticUsed n partial flags )) (PreH25 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray.full used n flags )
|--
  “ (((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) )) ”
.

Definition assign_addend_safety_wit_25 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row <= 2)) (PreH20 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH21 : (AlphameticAllLetters n board )) (PreH22 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH23 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH24 : (AlphameticUsed n partial flags )) (PreH25 : (AlphameticProgress n board column row carry partial )),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition assign_addend_safety_wit_26 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row <= 2)) (PreH20 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH21 : (AlphameticAllLetters n board )) (PreH22 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH23 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH24 : (AlphameticUsed n partial flags )) (PreH25 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray.full used n flags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition assign_addend_safety_wit_27 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row <= 2)) (PreH20 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH21 : (AlphameticAllLetters n board )) (PreH22 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH23 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH24 : (AlphameticUsed n partial flags )) (PreH25 : (AlphameticProgress n board column row carry partial )),
  ((( &( "letter" ) )) # Int  |->_)
  **  (IntArray.full digits n partial )
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "sum" ) )) # Int  |-> (((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ))
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray.full used n flags )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition assign_addend_safety_wit_28 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row <= 2)) (PreH20 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH21 : (AlphameticAllLetters n board )) (PreH22 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH23 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH24 : (AlphameticUsed n partial flags )) (PreH25 : (AlphameticProgress n board column row carry partial )),
  ((( &( "digit" ) )) # Int  |->_)
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)))
  **  (IntArray.full digits n partial )
  **  ((( &( "sum" ) )) # Int  |-> (((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ))
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray.full used n flags )
|--
  “ (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) <> (INT_MIN)) \/ (n <> (-1))) ”
  &&  “ (n <> 0) ”
.

Definition assign_addend_safety_wit_29 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row <= 2)) (PreH20 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH21 : (AlphameticAllLetters n board )) (PreH22 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH23 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH24 : (AlphameticUsed n partial flags )) (PreH25 : (AlphameticProgress n board column row carry partial )),
  ((( &( "next_carry" ) )) # Int  |->_)
  **  ((( &( "digit" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)))
  **  (IntArray.full digits n partial )
  **  ((( &( "sum" ) )) # Int  |-> (((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ))
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray.full used n flags )
|--
  “ (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) <> (INT_MIN)) \/ (n <> (-1))) ”
  &&  “ (n <> 0) ”
.

Definition assign_addend_safety_wit_30 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row <= 2)) (PreH20 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH21 : (AlphameticAllLetters n board )) (PreH22 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH23 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH24 : (AlphameticUsed n partial flags )) (PreH25 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  ((( &( "next_carry" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ))
  **  ((( &( "digit" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)))
  **  ((( &( "sum" ) )) # Int  |-> (((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ))
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray.full used n flags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition assign_addend_safety_wit_31 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) <> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))) (PreH2 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0)) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (1 <= n)) (PreH15 : (n <= 26)) (PreH16 : (0 <= column)) (PreH17 : (column < n)) (PreH18 : (0 <= carry)) (PreH19 : (carry <= 1)) (PreH20 : (0 <= row)) (PreH21 : (row <= 2)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH23 : (AlphameticAllLetters n board )) (PreH24 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH25 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH26 : (AlphameticUsed n partial flags )) (PreH27 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  ((( &( "next_carry" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ))
  **  ((( &( "digit" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)))
  **  ((( &( "sum" ) )) # Int  |-> (((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ))
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray.full used n flags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition assign_addend_safety_wit_32 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) = ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))) (PreH2 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0)) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (1 <= n)) (PreH15 : (n <= 26)) (PreH16 : (0 <= column)) (PreH17 : (column < n)) (PreH18 : (0 <= carry)) (PreH19 : (carry <= 1)) (PreH20 : (0 <= row)) (PreH21 : (row <= 2)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH23 : (AlphameticAllLetters n board )) (PreH24 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH25 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH26 : (AlphameticUsed n partial flags )) (PreH27 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  ((( &( "next_carry" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ))
  **  ((( &( "digit" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)))
  **  ((( &( "sum" ) )) # Int  |-> (((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ))
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray.full used n flags )
|--
  “ ((column - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column - 1 )) ”
.

Definition assign_addend_safety_wit_33 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) = ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))) (PreH2 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0)) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (1 <= n)) (PreH15 : (n <= 26)) (PreH16 : (0 <= column)) (PreH17 : (column < n)) (PreH18 : (0 <= carry)) (PreH19 : (carry <= 1)) (PreH20 : (0 <= row)) (PreH21 : (row <= 2)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH23 : (AlphameticAllLetters n board )) (PreH24 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH25 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH26 : (AlphameticUsed n partial flags )) (PreH27 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  ((( &( "next_carry" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ))
  **  ((( &( "digit" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)))
  **  ((( &( "sum" ) )) # Int  |-> (((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ))
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray.full used n flags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition assign_addend_safety_wit_34 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (row = 2)) (PreH13 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH14 : (0 <= letter)) (PreH15 : (letter < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH18 : (next_carry = (sum ÷ n ))) (PreH19 : (0 <= next_carry)) (PreH20 : (next_carry <= 1)) (PreH21 : (digit = (sum % ( n ) ))) (PreH22 : (0 <= digit)) (PreH23 : (digit < n)) (PreH24 : (1 <= n)) (PreH25 : (n <= 26)) (PreH26 : (0 <= column)) (PreH27 : (column < n)) (PreH28 : (0 <= carry)) (PreH29 : (carry <= 1)) (PreH30 : (0 <= row)) (PreH31 : (row <= 2)) (PreH32 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH33 : (AlphameticAllLetters n board )) (PreH34 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH35 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH36 : (AlphameticUsed n partial flags )) (PreH37 : (AlphameticProgress n board column row carry partial )) (PreH38 : ((Znth digit flags 0) <> 0)),
  (IntArray.full used n flags )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition assign_addend_safety_wit_35 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (row = 2)) (PreH13 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH14 : (0 <= letter)) (PreH15 : (letter < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH18 : (next_carry = (sum ÷ n ))) (PreH19 : (0 <= next_carry)) (PreH20 : (next_carry <= 1)) (PreH21 : (digit = (sum % ( n ) ))) (PreH22 : (0 <= digit)) (PreH23 : (digit < n)) (PreH24 : (1 <= n)) (PreH25 : (n <= 26)) (PreH26 : (0 <= column)) (PreH27 : (column < n)) (PreH28 : (0 <= carry)) (PreH29 : (carry <= 1)) (PreH30 : (0 <= row)) (PreH31 : (row <= 2)) (PreH32 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH33 : (AlphameticAllLetters n board )) (PreH34 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH35 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH36 : (AlphameticUsed n partial flags )) (PreH37 : (AlphameticProgress n board column row carry partial )) (PreH38 : ((Znth digit flags 0) = 0)),
  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n flags )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray2.full letters 3 26 board )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition assign_addend_safety_wit_36 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (row = 2)) (PreH13 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH14 : (0 <= letter)) (PreH15 : (letter < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH18 : (next_carry = (sum ÷ n ))) (PreH19 : (0 <= next_carry)) (PreH20 : (next_carry <= 1)) (PreH21 : (digit = (sum % ( n ) ))) (PreH22 : (0 <= digit)) (PreH23 : (digit < n)) (PreH24 : (1 <= n)) (PreH25 : (n <= 26)) (PreH26 : (0 <= column)) (PreH27 : (column < n)) (PreH28 : (0 <= carry)) (PreH29 : (carry <= 1)) (PreH30 : (0 <= row)) (PreH31 : (row <= 2)) (PreH32 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH33 : (AlphameticAllLetters n board )) (PreH34 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH35 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH36 : (AlphameticUsed n partial flags )) (PreH37 : (AlphameticProgress n board column row carry partial )) (PreH38 : ((Znth digit flags 0) = 0)),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray2.full letters 3 26 board )
|--
  “ ((column - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column - 1 )) ”
.

Definition assign_addend_safety_wit_37 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (row = 2)) (PreH13 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH14 : (0 <= letter)) (PreH15 : (letter < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH18 : (next_carry = (sum ÷ n ))) (PreH19 : (0 <= next_carry)) (PreH20 : (next_carry <= 1)) (PreH21 : (digit = (sum % ( n ) ))) (PreH22 : (0 <= digit)) (PreH23 : (digit < n)) (PreH24 : (1 <= n)) (PreH25 : (n <= 26)) (PreH26 : (0 <= column)) (PreH27 : (column < n)) (PreH28 : (0 <= carry)) (PreH29 : (carry <= 1)) (PreH30 : (0 <= row)) (PreH31 : (row <= 2)) (PreH32 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH33 : (AlphameticAllLetters n board )) (PreH34 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH35 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH36 : (AlphameticUsed n partial flags )) (PreH37 : (AlphameticProgress n board column row carry partial )) (PreH38 : ((Znth digit flags 0) = 0)),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray2.full letters 3 26 board )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition assign_addend_safety_wit_38 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final )) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval = 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
|--
  “ False ”
.

Definition assign_addend_safety_wit_39 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval <> 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
|--
  “ False ”
.

Definition assign_addend_safety_wit_40 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final )) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval <> 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition assign_addend_safety_wit_41 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval = 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition assign_addend_safety_wit_42 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval = 0)),
  (IntArray.full used n ((@replace_Znth Z) (digit) (0) (((@replace_Znth Z) (digit) (1) (flags)))) )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition assign_addend_safety_wit_43 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval = 0)),
  (IntArray.full used n ((@replace_Znth Z) (digit) (0) (((@replace_Znth Z) (digit) (1) (flags)))) )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition assign_addend_safety_wit_44 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval = 0)),
  (IntArray.full digits n ((@replace_Znth Z) (letter) ((-1)) (((@replace_Znth Z) (letter) (digit) (partial)))) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (0) (((@replace_Znth Z) (digit) (1) (flags)))) )
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition assign_addend_entail_wit_1 :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row < 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= ((@Znth Z) (column) ((Znth row board inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (column) ((Znth row board inhabitant)) (0)) < n) ”
  &&  “ (((@Znth Z) (column) ((Znth row board inhabitant)) (0)) = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row < 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  TT && emp 
|--
  “ (((@Znth Z) (column) ((Znth row board inhabitant)) (0)) < n) ”
  &&  “ (0 <= ((@Znth Z) (column) ((Znth row board inhabitant)) (0))) ”
  &&  emp
).

Definition assign_addend_entail_wit_1_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row < 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  (((@Znth Z) (column) ((Znth row board inhabitant)) (0)) < n)
.

Definition assign_addend_entail_wit_1_split_goal_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row < 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  (0 <= ((@Znth Z) (column) ((Znth row board inhabitant)) (0)))
.

Definition assign_addend_entail_wit_2 :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth letter partial 0) < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH14 : (AlphameticAllLetters n board )) (PreH15 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH16 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH17 : (AlphameticUsed n partial flags )) (PreH18 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (letter = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= (n - 1 ))) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth letter partial 0) < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH14 : (AlphameticAllLetters n board )) (PreH15 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH16 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH17 : (AlphameticUsed n partial flags )) (PreH18 : (AlphameticProgress n board column row carry partial )),
  TT && emp 
|--
  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= (n - 1 ))) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  emp
).

Definition assign_addend_entail_wit_2_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth letter partial 0) < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH14 : (AlphameticAllLetters n board )) (PreH15 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH16 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH17 : (AlphameticUsed n partial flags )) (PreH18 : (AlphameticProgress n board column row carry partial )),
  forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= (n - 1 )))
.

Definition assign_addend_entail_wit_2_split_goal_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth letter partial 0) < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH14 : (AlphameticAllLetters n board )) (PreH15 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH16 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH17 : (AlphameticUsed n partial flags )) (PreH18 : (AlphameticProgress n board column row carry partial )),
  (((@Znth Z) (letter) (partial) ((-1))) = (-1))
.

Definition assign_addend_entail_wit_3_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final )) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval = 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
|--
  “ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate )) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  “ (digit >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (letter = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ ((-1) <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit)) ”
  &&  “ (retval = 0) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
.

Definition assign_addend_entail_wit_3_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval = 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
|--
  “ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate )) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  “ (digit >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (letter = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ ((-1) <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit)) ”
  &&  “ (retval = 0) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
.

Definition assign_addend_entail_wit_4_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final )) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval <> 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
|--
  “ (retval = 1) ”
  &&  “ (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final ) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  “ (digit >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (letter = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ ((-1) <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit)) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
.

Definition assign_addend_entail_wit_4_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval <> 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
|--
  EX (final: (@list Z))  (final_flags: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final ) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  “ (digit >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (letter = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ ((-1) <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit)) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
.

Definition assign_addend_entail_wit_5_1 :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval = 0)),
  (IntArray.full digits n ((@replace_Znth Z) (letter) ((-1)) (((@replace_Znth Z) (letter) (digit) (partial)))) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (0) (((@replace_Znth Z) (digit) (1) (flags)))) )
  **  (IntArray2.full letters 3 26 board )
|--
  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (letter = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ ((-1) <= (digit - 1 )) ”
  &&  “ ((digit - 1 ) < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= (digit - 1 ))) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval = 0)),
  TT && emp 
|--
  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= (digit - 1 ))) ”
  &&  “ (((@replace_Znth Z) (letter) ((-1)) (((@replace_Znth Z) (letter) (digit) (partial)))) = partial) ”
  &&  “ (((@replace_Znth Z) (digit) (0) (((@replace_Znth Z) (digit) (1) (flags)))) = flags) ”
  &&  emp
).

Definition assign_addend_entail_wit_5_1_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval = 0)),
  forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= (digit - 1 )))
.

Definition assign_addend_entail_wit_5_1_split_goal_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval = 0)),
  (((@replace_Znth Z) (letter) ((-1)) (((@replace_Znth Z) (letter) (digit) (partial)))) = partial)
.

Definition assign_addend_entail_wit_5_1_split_goal_3 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval = 0)),
  (((@replace_Znth Z) (digit) (0) (((@replace_Znth Z) (digit) (1) (flags)))) = flags)
.

Definition assign_addend_entail_wit_5_2 :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth digit flags 0) <> 0)) (PreH2 : (digit >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : (0 <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : (0 <= row)) (PreH10 : (row < 2)) (PreH11 : (0 <= letter)) (PreH12 : (letter < n)) (PreH13 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH14 : ((-1) <= digit)) (PreH15 : (digit < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH18 : (AlphameticAllLetters n board )) (PreH19 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH20 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH21 : (AlphameticUsed n partial flags )) (PreH22 : (AlphameticProgress n board column row carry partial )) (PreH23 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full used n flags )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
|--
  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (letter = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ ((-1) <= (digit - 1 )) ”
  &&  “ ((digit - 1 ) < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= (digit - 1 ))) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth digit flags 0) <> 0)) (PreH2 : (digit >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : (0 <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : (0 <= row)) (PreH10 : (row < 2)) (PreH11 : (0 <= letter)) (PreH12 : (letter < n)) (PreH13 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH14 : ((-1) <= digit)) (PreH15 : (digit < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH18 : (AlphameticAllLetters n board )) (PreH19 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH20 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH21 : (AlphameticUsed n partial flags )) (PreH22 : (AlphameticProgress n board column row carry partial )) (PreH23 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  TT && emp 
|--
  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= (digit - 1 ))) ”
  &&  emp
).

Definition assign_addend_entail_wit_5_2_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth digit flags 0) <> 0)) (PreH2 : (digit >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : (0 <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : (0 <= row)) (PreH10 : (row < 2)) (PreH11 : (0 <= letter)) (PreH12 : (letter < n)) (PreH13 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH14 : ((-1) <= digit)) (PreH15 : (digit < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH18 : (AlphameticAllLetters n board )) (PreH19 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH20 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH21 : (AlphameticUsed n partial flags )) (PreH22 : (AlphameticProgress n board column row carry partial )) (PreH23 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= (digit - 1 )))
.

Definition assign_addend_entail_wit_6 :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row >= 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row >= 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  TT && emp 
|--
  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  emp
).

Definition assign_addend_entail_wit_6_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row >= 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)
.

Definition assign_addend_entail_wit_6_split_goal_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row >= 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))
.

Definition assign_addend_entail_wit_6_split_goal_3 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row >= 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)
.

Definition assign_addend_entail_wit_6_split_goal_4 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row >= 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))
.

Definition assign_addend_entail_wit_6_split_goal_5 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row >= 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  ((Znth column (Znth 2 board inhabitant) 0) < n)
.

Definition assign_addend_entail_wit_6_split_goal_6 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row >= 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  (0 <= (Znth column (Znth 2 board inhabitant) 0))
.

Definition assign_addend_entail_wit_6_split_goal_7 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row >= 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  ((Znth column (Znth 1 board inhabitant) 0) < n)
.

Definition assign_addend_entail_wit_6_split_goal_8 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row >= 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  (0 <= (Znth column (Znth 1 board inhabitant) 0))
.

Definition assign_addend_entail_wit_6_split_goal_9 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row >= 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  ((Znth column (Znth 0 board inhabitant) 0) < n)
.

Definition assign_addend_entail_wit_6_split_goal_10 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row >= 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  (0 <= (Znth column (Znth 0 board inhabitant) 0))
.

Definition assign_addend_entail_wit_7 :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) < 0)) (PreH2 : (row = 2)) (PreH3 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH4 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH5 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH6 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH7 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH8 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH9 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH10 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH11 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH12 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH13 : (1 <= n)) (PreH14 : (n <= 26)) (PreH15 : (0 <= column)) (PreH16 : (column < n)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= 1)) (PreH19 : (0 <= row)) (PreH20 : (row <= 2)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH22 : (AlphameticAllLetters n board )) (PreH23 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH24 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH25 : (AlphameticUsed n partial flags )) (PreH26 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (row = 2) ”
  &&  “ (((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) = (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ (0 <= ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) < n) ”
  &&  “ (((@Znth Z) (((@Znth Z) (column) ((Znth 2 board inhabitant)) (0))) (partial) ((-1))) = (-1)) ”
  &&  “ ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry )) ”
  &&  “ (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) = ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n )) ”
  &&  “ (0 <= ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n )) ”
  &&  “ (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) <= 1) ”
  &&  “ (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ) = ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) )) ”
  &&  “ (0 <= ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) )) ”
  &&  “ (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) < 0)) (PreH2 : (row = 2)) (PreH3 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH4 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH5 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH6 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH7 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH8 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH9 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH10 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH11 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH12 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH13 : (1 <= n)) (PreH14 : (n <= 26)) (PreH15 : (0 <= column)) (PreH16 : (column < n)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= 1)) (PreH19 : (0 <= row)) (PreH20 : (row <= 2)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH22 : (AlphameticAllLetters n board )) (PreH23 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH24 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH25 : (AlphameticUsed n partial flags )) (PreH26 : (AlphameticProgress n board column row carry partial )),
  TT && emp 
|--
  “ (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ) < n) ”
  &&  “ (0 <= ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) )) ”
  &&  “ (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) <= 1) ”
  &&  “ (0 <= ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n )) ”
  &&  “ (((@Znth Z) (((@Znth Z) (column) ((Znth 2 board inhabitant)) (0))) (partial) ((-1))) = (-1)) ”
  &&  emp
).

Definition assign_addend_entail_wit_7_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) < 0)) (PreH2 : (row = 2)) (PreH3 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH4 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH5 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH6 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH7 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH8 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH9 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH10 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH11 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH12 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH13 : (1 <= n)) (PreH14 : (n <= 26)) (PreH15 : (0 <= column)) (PreH16 : (column < n)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= 1)) (PreH19 : (0 <= row)) (PreH20 : (row <= 2)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH22 : (AlphameticAllLetters n board )) (PreH23 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH24 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH25 : (AlphameticUsed n partial flags )) (PreH26 : (AlphameticProgress n board column row carry partial )),
  (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ) < n)
.

Definition assign_addend_entail_wit_7_split_goal_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) < 0)) (PreH2 : (row = 2)) (PreH3 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH4 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH5 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH6 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH7 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH8 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH9 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH10 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH11 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH12 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH13 : (1 <= n)) (PreH14 : (n <= 26)) (PreH15 : (0 <= column)) (PreH16 : (column < n)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= 1)) (PreH19 : (0 <= row)) (PreH20 : (row <= 2)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH22 : (AlphameticAllLetters n board )) (PreH23 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH24 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH25 : (AlphameticUsed n partial flags )) (PreH26 : (AlphameticProgress n board column row carry partial )),
  (0 <= ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))
.

Definition assign_addend_entail_wit_7_split_goal_3 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) < 0)) (PreH2 : (row = 2)) (PreH3 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH4 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH5 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH6 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH7 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH8 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH9 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH10 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH11 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH12 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH13 : (1 <= n)) (PreH14 : (n <= 26)) (PreH15 : (0 <= column)) (PreH16 : (column < n)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= 1)) (PreH19 : (0 <= row)) (PreH20 : (row <= 2)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH22 : (AlphameticAllLetters n board )) (PreH23 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH24 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH25 : (AlphameticUsed n partial flags )) (PreH26 : (AlphameticProgress n board column row carry partial )),
  (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) <= 1)
.

Definition assign_addend_entail_wit_7_split_goal_4 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) < 0)) (PreH2 : (row = 2)) (PreH3 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH4 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH5 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH6 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH7 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH8 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH9 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH10 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH11 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH12 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH13 : (1 <= n)) (PreH14 : (n <= 26)) (PreH15 : (0 <= column)) (PreH16 : (column < n)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= 1)) (PreH19 : (0 <= row)) (PreH20 : (row <= 2)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH22 : (AlphameticAllLetters n board )) (PreH23 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH24 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH25 : (AlphameticUsed n partial flags )) (PreH26 : (AlphameticProgress n board column row carry partial )),
  (0 <= ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ))
.

Definition assign_addend_entail_wit_7_split_goal_5 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) < 0)) (PreH2 : (row = 2)) (PreH3 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH4 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH5 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH6 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH7 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH8 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH9 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH10 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH11 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH12 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH13 : (1 <= n)) (PreH14 : (n <= 26)) (PreH15 : (0 <= column)) (PreH16 : (column < n)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= 1)) (PreH19 : (0 <= row)) (PreH20 : (row <= 2)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH22 : (AlphameticAllLetters n board )) (PreH23 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH24 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH25 : (AlphameticUsed n partial flags )) (PreH26 : (AlphameticProgress n board column row carry partial )),
  (((@Znth Z) (((@Znth Z) (column) ((Znth 2 board inhabitant)) (0))) (partial) ((-1))) = (-1))
.

Definition assign_addend_entail_wit_8_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final )) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval = 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
|--
  “ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate )) ”
  &&  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (row = 2) ”
  &&  “ (letter = (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry )) ”
  &&  “ (next_carry = (sum ÷ n )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= 1) ”
  &&  “ (digit = (sum % ( n ) )) ”
  &&  “ (0 <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  “ (retval = 0) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
.

Definition assign_addend_entail_wit_8_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval = 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
|--
  “ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate )) ”
  &&  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (row = 2) ”
  &&  “ (letter = (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry )) ”
  &&  “ (next_carry = (sum ÷ n )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= 1) ”
  &&  “ (digit = (sum % ( n ) )) ”
  &&  “ (0 <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  “ (retval = 0) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
.

Definition assign_addend_entail_wit_9_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final )) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval <> 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
|--
  “ (retval = 1) ”
  &&  “ (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final ) ”
  &&  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (row = 2) ”
  &&  “ (letter = (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry )) ”
  &&  “ (next_carry = (sum ÷ n )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= 1) ”
  &&  “ (digit = (sum % ( n ) )) ”
  &&  “ (0 <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
.

Definition assign_addend_entail_wit_9_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval <> 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
|--
  EX (final: (@list Z))  (final_flags: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final ) ”
  &&  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (row = 2) ”
  &&  “ (letter = (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry )) ”
  &&  “ (next_carry = (sum ÷ n )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= 1) ”
  &&  “ (digit = (sum % ( n ) )) ”
  &&  “ (0 <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
.

Definition assign_addend_return_wit_1 :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval = 0)),
  (IntArray.full digits n ((@replace_Znth Z) (letter) ((-1)) (((@replace_Znth Z) (letter) (digit) (partial)))) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (0) (((@replace_Znth Z) (digit) (1) (flags)))) )
  **  (IntArray2.full letters 3 26 board )
|--
  “ (0 = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval = 0)),
  TT && emp 
|--
  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  “ (((@replace_Znth Z) (letter) ((-1)) (((@replace_Znth Z) (letter) ((sum % ( n ) )) (partial)))) = partial) ”
  &&  “ (((@replace_Znth Z) ((sum % ( n ) )) (0) (((@replace_Znth Z) ((sum % ( n ) )) (1) (flags)))) = flags) ”
  &&  emp
).

Definition assign_addend_return_wit_1_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval = 0)),
  forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate ))
.

Definition assign_addend_return_wit_1_split_goal_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval = 0)),
  (((@replace_Znth Z) (letter) ((-1)) (((@replace_Znth Z) (letter) ((sum % ( n ) )) (partial)))) = partial)
.

Definition assign_addend_return_wit_1_split_goal_3 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval = 0)),
  (((@replace_Znth Z) ((sum % ( n ) )) (0) (((@replace_Znth Z) ((sum % ( n ) )) (1) (flags)))) = flags)
.

Definition assign_addend_return_wit_2 :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final )) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval <> 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
|--
  EX (final_2: (@list Z))  (final_flags_2: (@list Z)) ,
  “ (1 = 1) ”
  &&  “ (AlphameticCandidate n board partial final_2 ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final_2 )
  **  (IntArray.full used n final_flags_2 )
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z) (final: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final )) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval <> 0)),
  TT && emp 
|--
  “ (AlphameticCandidate n board partial final ) ”
  &&  emp
).

Definition assign_addend_return_wit_2_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z) (final: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final )) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval <> 0)),
  (AlphameticCandidate n board partial final )
.

Definition assign_addend_return_wit_3 :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (row = 2)) (PreH13 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH14 : (0 <= letter)) (PreH15 : (letter < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH18 : (next_carry = (sum ÷ n ))) (PreH19 : (0 <= next_carry)) (PreH20 : (next_carry <= 1)) (PreH21 : (digit = (sum % ( n ) ))) (PreH22 : (0 <= digit)) (PreH23 : (digit < n)) (PreH24 : (1 <= n)) (PreH25 : (n <= 26)) (PreH26 : (0 <= column)) (PreH27 : (column < n)) (PreH28 : (0 <= carry)) (PreH29 : (carry <= 1)) (PreH30 : (0 <= row)) (PreH31 : (row <= 2)) (PreH32 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH33 : (AlphameticAllLetters n board )) (PreH34 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH35 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH36 : (AlphameticUsed n partial flags )) (PreH37 : (AlphameticProgress n board column row carry partial )) (PreH38 : ((Znth digit flags 0) <> 0)),
  (IntArray.full used n flags )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
|--
  “ (0 = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (row = 2)) (PreH13 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH14 : (0 <= letter)) (PreH15 : (letter < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH18 : (next_carry = (sum ÷ n ))) (PreH19 : (0 <= next_carry)) (PreH20 : (next_carry <= 1)) (PreH21 : (digit = (sum % ( n ) ))) (PreH22 : (0 <= digit)) (PreH23 : (digit < n)) (PreH24 : (1 <= n)) (PreH25 : (n <= 26)) (PreH26 : (0 <= column)) (PreH27 : (column < n)) (PreH28 : (0 <= carry)) (PreH29 : (carry <= 1)) (PreH30 : (0 <= row)) (PreH31 : (row <= 2)) (PreH32 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH33 : (AlphameticAllLetters n board )) (PreH34 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH35 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH36 : (AlphameticUsed n partial flags )) (PreH37 : (AlphameticProgress n board column row carry partial )) (PreH38 : ((Znth digit flags 0) <> 0)),
  TT && emp 
|--
  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  emp
).

Definition assign_addend_return_wit_3_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (row = 2)) (PreH13 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH14 : (0 <= letter)) (PreH15 : (letter < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH18 : (next_carry = (sum ÷ n ))) (PreH19 : (0 <= next_carry)) (PreH20 : (next_carry <= 1)) (PreH21 : (digit = (sum % ( n ) ))) (PreH22 : (0 <= digit)) (PreH23 : (digit < n)) (PreH24 : (1 <= n)) (PreH25 : (n <= 26)) (PreH26 : (0 <= column)) (PreH27 : (column < n)) (PreH28 : (0 <= carry)) (PreH29 : (carry <= 1)) (PreH30 : (0 <= row)) (PreH31 : (row <= 2)) (PreH32 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH33 : (AlphameticAllLetters n board )) (PreH34 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH35 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH36 : (AlphameticUsed n partial flags )) (PreH37 : (AlphameticProgress n board column row carry partial )) (PreH38 : ((Znth digit flags 0) <> 0)),
  forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate ))
.

Definition assign_addend_return_wit_4 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board partial final )) (PreH3 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) = ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))) (PreH4 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0)) (PreH5 : (row = 2)) (PreH6 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH10 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH11 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH15 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 26)) (PreH18 : (0 <= column)) (PreH19 : (column < n)) (PreH20 : (0 <= carry)) (PreH21 : (carry <= 1)) (PreH22 : (0 <= row)) (PreH23 : (row <= 2)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH25 : (AlphameticAllLetters n board )) (PreH26 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH27 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH28 : (AlphameticUsed n partial flags )) (PreH29 : (AlphameticProgress n board column row carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
|--
  EX (final_2: (@list Z))  (final_flags_2: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (AlphameticCandidate n board partial final_2 ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final_2 )
  **  (IntArray.full used n final_flags_2 )
.

Definition assign_addend_return_wit_5 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate ))) (PreH3 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) = ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))) (PreH4 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0)) (PreH5 : (row = 2)) (PreH6 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH10 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH11 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH15 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 26)) (PreH18 : (0 <= column)) (PreH19 : (column < n)) (PreH20 : (0 <= carry)) (PreH21 : (carry <= 1)) (PreH22 : (0 <= row)) (PreH23 : (row <= 2)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH25 : (AlphameticAllLetters n board )) (PreH26 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH27 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH28 : (AlphameticUsed n partial flags )) (PreH29 : (AlphameticProgress n board column row carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
.

Definition assign_addend_return_wit_6 :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) <> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))) (PreH2 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0)) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (1 <= n)) (PreH15 : (n <= 26)) (PreH16 : (0 <= column)) (PreH17 : (column < n)) (PreH18 : (0 <= carry)) (PreH19 : (carry <= 1)) (PreH20 : (0 <= row)) (PreH21 : (row <= 2)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH23 : (AlphameticAllLetters n board )) (PreH24 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH25 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH26 : (AlphameticUsed n partial flags )) (PreH27 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ (0 = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) <> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))) (PreH2 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0)) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (1 <= n)) (PreH15 : (n <= 26)) (PreH16 : (0 <= column)) (PreH17 : (column < n)) (PreH18 : (0 <= carry)) (PreH19 : (carry <= 1)) (PreH20 : (0 <= row)) (PreH21 : (row <= 2)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH23 : (AlphameticAllLetters n board )) (PreH24 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH25 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH26 : (AlphameticUsed n partial flags )) (PreH27 : (AlphameticProgress n board column row carry partial )),
  TT && emp 
|--
  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  emp
).

Definition assign_addend_return_wit_6_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) <> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))) (PreH2 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0)) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (1 <= n)) (PreH15 : (n <= 26)) (PreH16 : (0 <= column)) (PreH17 : (column < n)) (PreH18 : (0 <= carry)) (PreH19 : (carry <= 1)) (PreH20 : (0 <= row)) (PreH21 : (row <= 2)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH23 : (AlphameticAllLetters n board )) (PreH24 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH25 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH26 : (AlphameticUsed n partial flags )) (PreH27 : (AlphameticProgress n board column row carry partial )),
  forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate ))
.

Definition assign_addend_return_wit_7 :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : ((-1) <= digit)) (PreH14 : (digit < n)) (PreH15 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH17 : (AlphameticAllLetters n board )) (PreH18 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH19 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH20 : (AlphameticUsed n partial flags )) (PreH21 : (AlphameticProgress n board column row carry partial )) (PreH22 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (0 = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : ((-1) <= digit)) (PreH14 : (digit < n)) (PreH15 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH17 : (AlphameticAllLetters n board )) (PreH18 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH19 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH20 : (AlphameticUsed n partial flags )) (PreH21 : (AlphameticProgress n board column row carry partial )) (PreH22 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  TT && emp 
|--
  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  emp
).

Definition assign_addend_return_wit_7_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : ((-1) <= digit)) (PreH14 : (digit < n)) (PreH15 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH17 : (AlphameticAllLetters n board )) (PreH18 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH19 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH20 : (AlphameticUsed n partial flags )) (PreH21 : (AlphameticProgress n board column row carry partial )) (PreH22 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate ))
.

Definition assign_addend_return_wit_8 :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final )) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval <> 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
|--
  EX (final_2: (@list Z))  (final_flags_2: (@list Z)) ,
  “ (1 = 1) ”
  &&  “ (AlphameticCandidate n board partial final_2 ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final_2 )
  **  (IntArray.full used n final_flags_2 )
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (digit: Z) (retval: Z) (final: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final )) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval <> 0)),
  TT && emp 
|--
  “ (AlphameticCandidate n board partial final ) ”
  &&  emp
).

Definition assign_addend_return_wit_8_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z) (row: Z) (letter: Z) (digit: Z) (retval: Z) (final: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) final )) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval <> 0)),
  (AlphameticCandidate n board partial final )
.

Definition assign_addend_return_wit_9 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board partial final )) (PreH3 : ((Znth letter partial 0) >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : (0 <= column)) (PreH7 : (column < n)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 1)) (PreH10 : (0 <= row)) (PreH11 : (row < 2)) (PreH12 : (0 <= letter)) (PreH13 : (letter < n)) (PreH14 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH16 : (AlphameticAllLetters n board )) (PreH17 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH18 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH19 : (AlphameticUsed n partial flags )) (PreH20 : (AlphameticProgress n board column row carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
|--
  EX (final_2: (@list Z))  (final_flags_2: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (AlphameticCandidate n board partial final_2 ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final_2 )
  **  (IntArray.full used n final_flags_2 )
.

Definition assign_addend_return_wit_10 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate ))) (PreH3 : ((Znth letter partial 0) >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : (0 <= column)) (PreH7 : (column < n)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 1)) (PreH10 : (0 <= row)) (PreH11 : (row < 2)) (PreH12 : (0 <= letter)) (PreH13 : (letter < n)) (PreH14 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH16 : (AlphameticAllLetters n board )) (PreH17 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH18 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH19 : (AlphameticUsed n partial flags )) (PreH20 : (AlphameticProgress n board column row carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
.

Definition assign_addend_partial_solve_wit_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row < 2)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= 2)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column row carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (row < 2) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  ((((letters + (row * (26 * sizeof(INT)))) + (column * sizeof(INT)))) # Int  |-> ((@Znth Z) (column) ((Znth row board inhabitant)) (0)))
  **  (IntArray.missing_i (letters + (row * (26 * sizeof(INT)))) column 0 26 (Znth row board inhabitant) )
  **  (IntArray2.missing_i letters row 0 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
.

Definition assign_addend_partial_solve_wit_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 26)) (PreH3 : (0 <= column)) (PreH4 : (column < n)) (PreH5 : (0 <= carry)) (PreH6 : (carry <= 1)) (PreH7 : (0 <= row)) (PreH8 : (row < 2)) (PreH9 : (0 <= letter)) (PreH10 : (letter < n)) (PreH11 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH13 : (AlphameticAllLetters n board )) (PreH14 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH15 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH16 : (AlphameticUsed n partial flags )) (PreH17 : (AlphameticProgress n board column row carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (letter = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  (((digits + (letter * sizeof(INT)))) # Int  |-> (Znth letter partial 0))
  **  (IntArray.missing_i digits letter 0 n partial )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
.

Definition assign_addend_partial_solve_wit_3_pure :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth letter partial 0) >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH14 : (AlphameticAllLetters n board )) (PreH15 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH16 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH17 : (AlphameticUsed n partial flags )) (PreH18 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ (AlphameticProgress n board column (row + 1 ) carry partial ) ”
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z)  `(Inhabited (@list Z)) (PreH1 : (letter <= INT_MAX)) (PreH2 : (row <= INT_MAX)) (PreH3 : (carry <= INT_MAX)) (PreH4 : (column <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (letter >= INT_MIN)) (PreH7 : (row >= INT_MIN)) (PreH8 : (carry >= INT_MIN)) (PreH9 : (column >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : ((Znth letter partial 0) >= 0)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row < 2)) (PreH20 : (0 <= letter)) (PreH21 : (letter < n)) (PreH22 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH24 : (AlphameticAllLetters n board )) (PreH25 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH26 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH27 : (AlphameticUsed n partial flags )) (PreH28 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ (AlphameticProgress n board column (row + 1 ) carry partial ) ”
).

Definition assign_addend_partial_solve_wit_3_pure_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z)  `(Inhabited (@list Z)) (PreH1 : (letter <= INT_MAX)) (PreH2 : (row <= INT_MAX)) (PreH3 : (carry <= INT_MAX)) (PreH4 : (column <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (letter >= INT_MIN)) (PreH7 : (row >= INT_MIN)) (PreH8 : (carry >= INT_MIN)) (PreH9 : (column >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : ((Znth letter partial 0) >= 0)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row < 2)) (PreH20 : (0 <= letter)) (PreH21 : (letter < n)) (PreH22 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH24 : (AlphameticAllLetters n board )) (PreH25 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH26 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH27 : (AlphameticUsed n partial flags )) (PreH28 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ (AlphameticProgress n board column (row + 1 ) carry partial ) ”
.

Definition assign_addend_partial_solve_wit_3_aux :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth letter partial 0) >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH14 : (AlphameticAllLetters n board )) (PreH15 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH16 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH17 : (AlphameticUsed n partial flags )) (PreH18 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= (row + 1 )) ”
  &&  “ ((row + 1 ) <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column (row + 1 ) carry partial ) ”
  &&  “ ((Znth letter partial 0) >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (letter = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
.

Definition assign_addend_partial_solve_wit_3 := assign_addend_partial_solve_wit_3_pure -> assign_addend_partial_solve_wit_3_aux.

Definition assign_addend_partial_solve_wit_4 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : (0 <= row)) (PreH9 : (row < 2)) (PreH10 : (0 <= letter)) (PreH11 : (letter < n)) (PreH12 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH13 : ((-1) <= digit)) (PreH14 : (digit < n)) (PreH15 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH17 : (AlphameticAllLetters n board )) (PreH18 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH19 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH20 : (AlphameticUsed n partial flags )) (PreH21 : (AlphameticProgress n board column row carry partial )) (PreH22 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (digit >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (letter = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ ((-1) <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit)) ”
  &&  (((used + (digit * sizeof(INT)))) # Int  |-> (Znth digit flags 0))
  **  (IntArray.missing_i used digit 0 n flags )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
.

Definition assign_addend_partial_solve_wit_5 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth digit flags 0) = 0)) (PreH2 : (digit >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : (0 <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : (0 <= row)) (PreH10 : (row < 2)) (PreH11 : (0 <= letter)) (PreH12 : (letter < n)) (PreH13 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH14 : ((-1) <= digit)) (PreH15 : (digit < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH18 : (AlphameticAllLetters n board )) (PreH19 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH20 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH21 : (AlphameticUsed n partial flags )) (PreH22 : (AlphameticProgress n board column row carry partial )) (PreH23 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full used n flags )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
|--
  “ ((Znth digit flags 0) = 0) ”
  &&  “ (digit >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (letter = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ ((-1) <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit)) ”
  &&  (((digits + (letter * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i digits letter 0 n partial )
  **  (IntArray.full used n flags )
  **  (IntArray2.full letters 3 26 board )
.

Definition assign_addend_partial_solve_wit_6 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth digit flags 0) = 0)) (PreH2 : (digit >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : (0 <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : (0 <= row)) (PreH10 : (row < 2)) (PreH11 : (0 <= letter)) (PreH12 : (letter < n)) (PreH13 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH14 : ((-1) <= digit)) (PreH15 : (digit < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH18 : (AlphameticAllLetters n board )) (PreH19 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH20 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH21 : (AlphameticUsed n partial flags )) (PreH22 : (AlphameticProgress n board column row carry partial )) (PreH23 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n flags )
  **  (IntArray2.full letters 3 26 board )
|--
  “ ((Znth digit flags 0) = 0) ”
  &&  “ (digit >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (letter = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ ((-1) <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit)) ”
  &&  (((used + (digit * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i used digit 0 n flags )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray2.full letters 3 26 board )
.

Definition assign_addend_partial_solve_wit_7_pure :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth digit flags 0) = 0)) (PreH2 : (digit >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : (0 <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : (0 <= row)) (PreH10 : (row < 2)) (PreH11 : (0 <= letter)) (PreH12 : (letter < n)) (PreH13 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH14 : ((-1) <= digit)) (PreH15 : (digit < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH18 : (AlphameticAllLetters n board )) (PreH19 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH20 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH21 : (AlphameticUsed n partial flags )) (PreH22 : (AlphameticProgress n board column row carry partial )) (PreH23 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full letters 3 26 board )
|--
  “ (AlphameticProgress n board column (row + 1 ) carry ((@replace_Znth Z) (letter) (digit) (partial)) ) ”
  &&  “ (AlphameticUsed n ((@replace_Znth Z) (letter) (digit) (partial)) ((@replace_Znth Z) (digit) (1) (flags)) ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) ((@replace_Znth Z) (letter) (digit) (partial)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) ((@replace_Znth Z) (letter) (digit) (partial)) ) ”
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit <= INT_MAX)) (PreH2 : (letter <= INT_MAX)) (PreH3 : (row <= INT_MAX)) (PreH4 : (carry <= INT_MAX)) (PreH5 : (column <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (digit >= INT_MIN)) (PreH8 : (letter >= INT_MIN)) (PreH9 : (row >= INT_MIN)) (PreH10 : (carry >= INT_MIN)) (PreH11 : (column >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : ((Znth digit flags 0) = 0)) (PreH14 : (digit >= 0)) (PreH15 : (1 <= n)) (PreH16 : (n <= 26)) (PreH17 : (0 <= column)) (PreH18 : (column < n)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= 1)) (PreH21 : (0 <= row)) (PreH22 : (row < 2)) (PreH23 : (0 <= letter)) (PreH24 : (letter < n)) (PreH25 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH26 : ((-1) <= digit)) (PreH27 : (digit < n)) (PreH28 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH29 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH30 : (AlphameticAllLetters n board )) (PreH31 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH32 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH33 : (AlphameticUsed n partial flags )) (PreH34 : (AlphameticProgress n board column row carry partial )) (PreH35 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full letters 3 26 board )
|--
  “ ((@Forall Z) (Z.le ((-1))) ((@replace_Znth Z) (letter) (digit) (partial)) ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) ((@replace_Znth Z) (letter) (digit) (partial)) ) ”
  &&  “ (AlphameticUsed n ((@replace_Znth Z) (letter) (digit) (partial)) ((@replace_Znth Z) (digit) (1) (flags)) ) ”
  &&  “ (AlphameticProgress n board column (row + 1 ) carry ((@replace_Znth Z) (letter) (digit) (partial)) ) ”
).

Definition assign_addend_partial_solve_wit_7_pure_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit <= INT_MAX)) (PreH2 : (letter <= INT_MAX)) (PreH3 : (row <= INT_MAX)) (PreH4 : (carry <= INT_MAX)) (PreH5 : (column <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (digit >= INT_MIN)) (PreH8 : (letter >= INT_MIN)) (PreH9 : (row >= INT_MIN)) (PreH10 : (carry >= INT_MIN)) (PreH11 : (column >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : ((Znth digit flags 0) = 0)) (PreH14 : (digit >= 0)) (PreH15 : (1 <= n)) (PreH16 : (n <= 26)) (PreH17 : (0 <= column)) (PreH18 : (column < n)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= 1)) (PreH21 : (0 <= row)) (PreH22 : (row < 2)) (PreH23 : (0 <= letter)) (PreH24 : (letter < n)) (PreH25 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH26 : ((-1) <= digit)) (PreH27 : (digit < n)) (PreH28 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH29 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH30 : (AlphameticAllLetters n board )) (PreH31 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH32 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH33 : (AlphameticUsed n partial flags )) (PreH34 : (AlphameticProgress n board column row carry partial )) (PreH35 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full letters 3 26 board )
|--
  “ ((@Forall Z) (Z.le ((-1))) ((@replace_Znth Z) (letter) (digit) (partial)) ) ”
.

Definition assign_addend_partial_solve_wit_7_pure_split_goal_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit <= INT_MAX)) (PreH2 : (letter <= INT_MAX)) (PreH3 : (row <= INT_MAX)) (PreH4 : (carry <= INT_MAX)) (PreH5 : (column <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (digit >= INT_MIN)) (PreH8 : (letter >= INT_MIN)) (PreH9 : (row >= INT_MIN)) (PreH10 : (carry >= INT_MIN)) (PreH11 : (column >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : ((Znth digit flags 0) = 0)) (PreH14 : (digit >= 0)) (PreH15 : (1 <= n)) (PreH16 : (n <= 26)) (PreH17 : (0 <= column)) (PreH18 : (column < n)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= 1)) (PreH21 : (0 <= row)) (PreH22 : (row < 2)) (PreH23 : (0 <= letter)) (PreH24 : (letter < n)) (PreH25 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH26 : ((-1) <= digit)) (PreH27 : (digit < n)) (PreH28 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH29 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH30 : (AlphameticAllLetters n board )) (PreH31 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH32 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH33 : (AlphameticUsed n partial flags )) (PreH34 : (AlphameticProgress n board column row carry partial )) (PreH35 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full letters 3 26 board )
|--
  “ ((@Forall Z) (Z.ge ((n - 1 ))) ((@replace_Znth Z) (letter) (digit) (partial)) ) ”
.

Definition assign_addend_partial_solve_wit_7_pure_split_goal_3 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit <= INT_MAX)) (PreH2 : (letter <= INT_MAX)) (PreH3 : (row <= INT_MAX)) (PreH4 : (carry <= INT_MAX)) (PreH5 : (column <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (digit >= INT_MIN)) (PreH8 : (letter >= INT_MIN)) (PreH9 : (row >= INT_MIN)) (PreH10 : (carry >= INT_MIN)) (PreH11 : (column >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : ((Znth digit flags 0) = 0)) (PreH14 : (digit >= 0)) (PreH15 : (1 <= n)) (PreH16 : (n <= 26)) (PreH17 : (0 <= column)) (PreH18 : (column < n)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= 1)) (PreH21 : (0 <= row)) (PreH22 : (row < 2)) (PreH23 : (0 <= letter)) (PreH24 : (letter < n)) (PreH25 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH26 : ((-1) <= digit)) (PreH27 : (digit < n)) (PreH28 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH29 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH30 : (AlphameticAllLetters n board )) (PreH31 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH32 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH33 : (AlphameticUsed n partial flags )) (PreH34 : (AlphameticProgress n board column row carry partial )) (PreH35 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full letters 3 26 board )
|--
  “ (AlphameticUsed n ((@replace_Znth Z) (letter) (digit) (partial)) ((@replace_Znth Z) (digit) (1) (flags)) ) ”
.

Definition assign_addend_partial_solve_wit_7_pure_split_goal_4 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit <= INT_MAX)) (PreH2 : (letter <= INT_MAX)) (PreH3 : (row <= INT_MAX)) (PreH4 : (carry <= INT_MAX)) (PreH5 : (column <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (digit >= INT_MIN)) (PreH8 : (letter >= INT_MIN)) (PreH9 : (row >= INT_MIN)) (PreH10 : (carry >= INT_MIN)) (PreH11 : (column >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : ((Znth digit flags 0) = 0)) (PreH14 : (digit >= 0)) (PreH15 : (1 <= n)) (PreH16 : (n <= 26)) (PreH17 : (0 <= column)) (PreH18 : (column < n)) (PreH19 : (0 <= carry)) (PreH20 : (carry <= 1)) (PreH21 : (0 <= row)) (PreH22 : (row < 2)) (PreH23 : (0 <= letter)) (PreH24 : (letter < n)) (PreH25 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH26 : ((-1) <= digit)) (PreH27 : (digit < n)) (PreH28 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH29 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH30 : (AlphameticAllLetters n board )) (PreH31 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH32 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH33 : (AlphameticUsed n partial flags )) (PreH34 : (AlphameticProgress n board column row carry partial )) (PreH35 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full letters 3 26 board )
|--
  “ (AlphameticProgress n board column (row + 1 ) carry ((@replace_Znth Z) (letter) (digit) (partial)) ) ”
.

Definition assign_addend_partial_solve_wit_7_aux :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth digit flags 0) = 0)) (PreH2 : (digit >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : (0 <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : (0 <= row)) (PreH10 : (row < 2)) (PreH11 : (0 <= letter)) (PreH12 : (letter < n)) (PreH13 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH14 : ((-1) <= digit)) (PreH15 : (digit < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH18 : (AlphameticAllLetters n board )) (PreH19 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH20 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH21 : (AlphameticUsed n partial flags )) (PreH22 : (AlphameticProgress n board column row carry partial )) (PreH23 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray2.full letters 3 26 board )
|--
  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= (row + 1 )) ”
  &&  “ ((row + 1 ) <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) ((@replace_Znth Z) (letter) (digit) (partial)) ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) ((@replace_Znth Z) (letter) (digit) (partial)) ) ”
  &&  “ (AlphameticUsed n ((@replace_Znth Z) (letter) (digit) (partial)) ((@replace_Znth Z) (digit) (1) (flags)) ) ”
  &&  “ (AlphameticProgress n board column (row + 1 ) carry ((@replace_Znth Z) (letter) (digit) (partial)) ) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  “ (digit >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (letter = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ ((-1) <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit)) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
.

Definition assign_addend_partial_solve_wit_7 := assign_addend_partial_solve_wit_7_pure -> assign_addend_partial_solve_wit_7_aux.

Definition assign_addend_partial_solve_wit_8 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval = 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
|--
  “ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate )) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  “ (digit >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (letter = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ ((-1) <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit)) ”
  &&  “ (retval = 0) ”
  &&  (((used + (digit * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i used digit 0 n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
.

Definition assign_addend_partial_solve_wit_9 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : ((Znth digit flags 0) = 0)) (PreH4 : (digit >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 26)) (PreH7 : (0 <= column)) (PreH8 : (column < n)) (PreH9 : (0 <= carry)) (PreH10 : (carry <= 1)) (PreH11 : (0 <= row)) (PreH12 : (row < 2)) (PreH13 : (0 <= letter)) (PreH14 : (letter < n)) (PreH15 : (letter = (Znth column (Znth row board inhabitant) 0))) (PreH16 : ((-1) <= digit)) (PreH17 : (digit < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH20 : (AlphameticAllLetters n board )) (PreH21 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH22 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH23 : (AlphameticUsed n partial flags )) (PreH24 : (AlphameticProgress n board column row carry partial )) (PreH25 : forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit))) (PreH26 : (retval = 0)),
  (IntArray.full used n ((@replace_Znth Z) (digit) (0) (((@replace_Znth Z) (digit) (1) (flags)))) )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
|--
  “ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate )) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  “ (digit >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 2) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (letter = (Znth column (Znth row board inhabitant) 0)) ”
  &&  “ ((-1) <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ forall (candidate : (@list Z)), ((AlphameticCandidate n board partial candidate ) -> (((@Znth Z) (letter) (candidate) ((-1))) <= digit)) ”
  &&  “ (retval = 0) ”
  &&  (((digits + (letter * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i digits letter 0 n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (0) (((@replace_Znth Z) (digit) (1) (flags)))) )
  **  (IntArray2.full letters 3 26 board )
.

Definition assign_addend_partial_solve_wit_10 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row <= 2)) (PreH20 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH21 : (AlphameticAllLetters n board )) (PreH22 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH23 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH24 : (AlphameticUsed n partial flags )) (PreH25 : (AlphameticProgress n board column row carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  ((((letters + (0 * (26 * sizeof(INT)))) + (column * sizeof(INT)))) # Int  |-> ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)))
  **  (IntArray.missing_i (letters + (0 * (26 * sizeof(INT)))) column 0 26 (Znth 0 board inhabitant) )
  **  (IntArray2.missing_i letters 0 0 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
.

Definition assign_addend_partial_solve_wit_11 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row <= 2)) (PreH20 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH21 : (AlphameticAllLetters n board )) (PreH22 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH23 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH24 : (AlphameticUsed n partial flags )) (PreH25 : (AlphameticProgress n board column row carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  (((digits + (((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) * sizeof(INT)))) # Int  |-> (Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0))
  **  (IntArray.missing_i digits ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) 0 n partial )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
.

Definition assign_addend_partial_solve_wit_12 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row <= 2)) (PreH20 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH21 : (AlphameticAllLetters n board )) (PreH22 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH23 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH24 : (AlphameticUsed n partial flags )) (PreH25 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  ((((letters + (1 * (26 * sizeof(INT)))) + (column * sizeof(INT)))) # Int  |-> ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)))
  **  (IntArray.missing_i (letters + (1 * (26 * sizeof(INT)))) column 0 26 (Znth 1 board inhabitant) )
  **  (IntArray2.missing_i letters 1 0 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
.

Definition assign_addend_partial_solve_wit_13 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row <= 2)) (PreH20 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH21 : (AlphameticAllLetters n board )) (PreH22 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH23 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH24 : (AlphameticUsed n partial flags )) (PreH25 : (AlphameticProgress n board column row carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  (((digits + (((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) * sizeof(INT)))) # Int  |-> (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0))
  **  (IntArray.missing_i digits ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) 0 n partial )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
.

Definition assign_addend_partial_solve_wit_14 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row <= 2)) (PreH20 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH21 : (AlphameticAllLetters n board )) (PreH22 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH23 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH24 : (AlphameticUsed n partial flags )) (PreH25 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  ((((letters + (2 * (26 * sizeof(INT)))) + (column * sizeof(INT)))) # Int  |-> ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)))
  **  (IntArray.missing_i (letters + (2 * (26 * sizeof(INT)))) column 0 26 (Znth 2 board inhabitant) )
  **  (IntArray2.missing_i letters 2 0 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
.

Definition assign_addend_partial_solve_wit_15 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (1 <= n)) (PreH13 : (n <= 26)) (PreH14 : (0 <= column)) (PreH15 : (column < n)) (PreH16 : (0 <= carry)) (PreH17 : (carry <= 1)) (PreH18 : (0 <= row)) (PreH19 : (row <= 2)) (PreH20 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH21 : (AlphameticAllLetters n board )) (PreH22 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH23 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH24 : (AlphameticUsed n partial flags )) (PreH25 : (AlphameticProgress n board column row carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  (((digits + (((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) * sizeof(INT)))) # Int  |-> (Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0))
  **  (IntArray.missing_i digits ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) 0 n partial )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
.

Definition assign_addend_partial_solve_wit_16 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0)) (PreH2 : (row = 2)) (PreH3 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH4 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH5 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH6 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH7 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH8 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH9 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH10 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH11 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH12 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH13 : (1 <= n)) (PreH14 : (n <= 26)) (PreH15 : (0 <= column)) (PreH16 : (column < n)) (PreH17 : (0 <= carry)) (PreH18 : (carry <= 1)) (PreH19 : (0 <= row)) (PreH20 : (row <= 2)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH22 : (AlphameticAllLetters n board )) (PreH23 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH24 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH25 : (AlphameticUsed n partial flags )) (PreH26 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0) ”
  &&  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  (((digits + (((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) * sizeof(INT)))) # Int  |-> (Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0))
  **  (IntArray.missing_i digits ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) 0 n partial )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
.

Definition assign_addend_partial_solve_wit_17_pure :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) = ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))) (PreH2 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0)) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (1 <= n)) (PreH15 : (n <= 26)) (PreH16 : (0 <= column)) (PreH17 : (column < n)) (PreH18 : (0 <= carry)) (PreH19 : (carry <= 1)) (PreH20 : (0 <= row)) (PreH21 : (row <= 2)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH23 : (AlphameticAllLetters n board )) (PreH24 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH25 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH26 : (AlphameticUsed n partial flags )) (PreH27 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  ((( &( "next_carry" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ))
  **  ((( &( "digit" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)))
  **  ((( &( "sum" ) )) # Int  |-> (((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ))
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray.full used n flags )
|--
  “ (AlphameticProgress n board (column - 1 ) 0 ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) partial ) ”
  &&  “ (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) <= 1) ”
  &&  “ (0 <= ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n )) ”
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (carry <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (column <= INT_MAX)) (PreH4 : (row <= INT_MAX)) (PreH5 : ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) <= INT_MAX)) (PreH6 : (((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) <= INT_MAX)) (PreH7 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ) <= INT_MAX)) (PreH8 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) <= INT_MAX)) (PreH9 : (carry >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (column >= INT_MIN)) (PreH12 : (row >= INT_MIN)) (PreH13 : ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) >= INT_MIN)) (PreH14 : (((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) >= INT_MIN)) (PreH15 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ) >= INT_MIN)) (PreH16 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) >= INT_MIN)) (PreH17 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) = ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))) (PreH18 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0)) (PreH19 : (row = 2)) (PreH20 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH21 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH22 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH23 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH24 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH25 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH26 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH27 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH28 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH29 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH30 : (1 <= n)) (PreH31 : (n <= 26)) (PreH32 : (0 <= column)) (PreH33 : (column < n)) (PreH34 : (0 <= carry)) (PreH35 : (carry <= 1)) (PreH36 : (0 <= row)) (PreH37 : (row <= 2)) (PreH38 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH39 : (AlphameticAllLetters n board )) (PreH40 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH41 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH42 : (AlphameticUsed n partial flags )) (PreH43 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  ((( &( "next_carry" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ))
  **  ((( &( "digit" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)))
  **  ((( &( "sum" ) )) # Int  |-> (((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ))
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray.full used n flags )
|--
  “ (0 <= ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n )) ”
  &&  “ (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) <= 1) ”
  &&  “ (AlphameticProgress n board (column - 1 ) 0 ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) partial ) ”
).

Definition assign_addend_partial_solve_wit_17_pure_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (carry <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (column <= INT_MAX)) (PreH4 : (row <= INT_MAX)) (PreH5 : ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) <= INT_MAX)) (PreH6 : (((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) <= INT_MAX)) (PreH7 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ) <= INT_MAX)) (PreH8 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) <= INT_MAX)) (PreH9 : (carry >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (column >= INT_MIN)) (PreH12 : (row >= INT_MIN)) (PreH13 : ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) >= INT_MIN)) (PreH14 : (((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) >= INT_MIN)) (PreH15 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ) >= INT_MIN)) (PreH16 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) >= INT_MIN)) (PreH17 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) = ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))) (PreH18 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0)) (PreH19 : (row = 2)) (PreH20 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH21 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH22 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH23 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH24 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH25 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH26 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH27 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH28 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH29 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH30 : (1 <= n)) (PreH31 : (n <= 26)) (PreH32 : (0 <= column)) (PreH33 : (column < n)) (PreH34 : (0 <= carry)) (PreH35 : (carry <= 1)) (PreH36 : (0 <= row)) (PreH37 : (row <= 2)) (PreH38 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH39 : (AlphameticAllLetters n board )) (PreH40 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH41 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH42 : (AlphameticUsed n partial flags )) (PreH43 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  ((( &( "next_carry" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ))
  **  ((( &( "digit" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)))
  **  ((( &( "sum" ) )) # Int  |-> (((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ))
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray.full used n flags )
|--
  “ (0 <= ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n )) ”
.

Definition assign_addend_partial_solve_wit_17_pure_split_goal_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (carry <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (column <= INT_MAX)) (PreH4 : (row <= INT_MAX)) (PreH5 : ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) <= INT_MAX)) (PreH6 : (((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) <= INT_MAX)) (PreH7 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ) <= INT_MAX)) (PreH8 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) <= INT_MAX)) (PreH9 : (carry >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (column >= INT_MIN)) (PreH12 : (row >= INT_MIN)) (PreH13 : ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) >= INT_MIN)) (PreH14 : (((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) >= INT_MIN)) (PreH15 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ) >= INT_MIN)) (PreH16 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) >= INT_MIN)) (PreH17 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) = ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))) (PreH18 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0)) (PreH19 : (row = 2)) (PreH20 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH21 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH22 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH23 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH24 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH25 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH26 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH27 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH28 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH29 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH30 : (1 <= n)) (PreH31 : (n <= 26)) (PreH32 : (0 <= column)) (PreH33 : (column < n)) (PreH34 : (0 <= carry)) (PreH35 : (carry <= 1)) (PreH36 : (0 <= row)) (PreH37 : (row <= 2)) (PreH38 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH39 : (AlphameticAllLetters n board )) (PreH40 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH41 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH42 : (AlphameticUsed n partial flags )) (PreH43 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  ((( &( "next_carry" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ))
  **  ((( &( "digit" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)))
  **  ((( &( "sum" ) )) # Int  |-> (((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ))
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray.full used n flags )
|--
  “ (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) <= 1) ”
.

Definition assign_addend_partial_solve_wit_17_pure_split_goal_3 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : (carry <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (column <= INT_MAX)) (PreH4 : (row <= INT_MAX)) (PreH5 : ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) <= INT_MAX)) (PreH6 : (((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) <= INT_MAX)) (PreH7 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ) <= INT_MAX)) (PreH8 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) <= INT_MAX)) (PreH9 : (carry >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (column >= INT_MIN)) (PreH12 : (row >= INT_MIN)) (PreH13 : ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) >= INT_MIN)) (PreH14 : (((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) >= INT_MIN)) (PreH15 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ) >= INT_MIN)) (PreH16 : (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) >= INT_MIN)) (PreH17 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) = ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))) (PreH18 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0)) (PreH19 : (row = 2)) (PreH20 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH21 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH22 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH23 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH24 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH25 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH26 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH27 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH28 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH29 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH30 : (1 <= n)) (PreH31 : (n <= 26)) (PreH32 : (0 <= column)) (PreH33 : (column < n)) (PreH34 : (0 <= carry)) (PreH35 : (carry <= 1)) (PreH36 : (0 <= row)) (PreH37 : (row <= 2)) (PreH38 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH39 : (AlphameticAllLetters n board )) (PreH40 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH41 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH42 : (AlphameticUsed n partial flags )) (PreH43 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  ((( &( "next_carry" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ))
  **  ((( &( "digit" ) )) # Int  |-> ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))
  **  (IntArray2.full letters 3 26 board )
  **  ((( &( "letter" ) )) # Int  |-> ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)))
  **  ((( &( "sum" ) )) # Int  |-> (((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ))
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray.full used n flags )
|--
  “ (AlphameticProgress n board (column - 1 ) 0 ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) partial ) ”
.

Definition assign_addend_partial_solve_wit_17_aux :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) = ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) ))) (PreH2 : ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0)) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (1 <= n)) (PreH15 : (n <= 26)) (PreH16 : (0 <= column)) (PreH17 : (column < n)) (PreH18 : (0 <= carry)) (PreH19 : (carry <= 1)) (PreH20 : (0 <= row)) (PreH21 : (row <= 2)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH23 : (AlphameticAllLetters n board )) (PreH24 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH25 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH26 : (AlphameticUsed n partial flags )) (PreH27 : (AlphameticProgress n board column row carry partial )),
  (IntArray.full digits n partial )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full used n flags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ ((-1) <= (column - 1 )) ”
  &&  “ ((column - 1 ) < n) ”
  &&  “ (0 <= ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n )) ”
  &&  “ (((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) <= 1) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board (column - 1 ) 0 ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) ÷ n ) partial ) ”
  &&  “ ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) = ((((Znth ((@Znth Z) (column) ((Znth 0 board inhabitant)) (0)) partial 0) + (Znth ((@Znth Z) (column) ((Znth 1 board inhabitant)) (0)) partial 0) ) + carry ) % ( n ) )) ”
  &&  “ ((Znth ((@Znth Z) (column) ((Znth 2 board inhabitant)) (0)) partial 0) >= 0) ”
  &&  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
.

Definition assign_addend_partial_solve_wit_17 := assign_addend_partial_solve_wit_17_pure -> assign_addend_partial_solve_wit_17_aux.

Definition assign_addend_partial_solve_wit_18 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (row = 2)) (PreH13 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH14 : (0 <= letter)) (PreH15 : (letter < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH18 : (next_carry = (sum ÷ n ))) (PreH19 : (0 <= next_carry)) (PreH20 : (next_carry <= 1)) (PreH21 : (digit = (sum % ( n ) ))) (PreH22 : (0 <= digit)) (PreH23 : (digit < n)) (PreH24 : (1 <= n)) (PreH25 : (n <= 26)) (PreH26 : (0 <= column)) (PreH27 : (column < n)) (PreH28 : (0 <= carry)) (PreH29 : (carry <= 1)) (PreH30 : (0 <= row)) (PreH31 : (row <= 2)) (PreH32 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH33 : (AlphameticAllLetters n board )) (PreH34 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH35 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH36 : (AlphameticUsed n partial flags )) (PreH37 : (AlphameticProgress n board column row carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (row = 2) ”
  &&  “ (letter = (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry )) ”
  &&  “ (next_carry = (sum ÷ n )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= 1) ”
  &&  “ (digit = (sum % ( n ) )) ”
  &&  “ (0 <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  (((used + (digit * sizeof(INT)))) # Int  |-> (Znth digit flags 0))
  **  (IntArray.missing_i used digit 0 n flags )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
.

Definition assign_addend_partial_solve_wit_19 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (row = 2)) (PreH13 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH14 : (0 <= letter)) (PreH15 : (letter < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH18 : (next_carry = (sum ÷ n ))) (PreH19 : (0 <= next_carry)) (PreH20 : (next_carry <= 1)) (PreH21 : (digit = (sum % ( n ) ))) (PreH22 : (0 <= digit)) (PreH23 : (digit < n)) (PreH24 : (1 <= n)) (PreH25 : (n <= 26)) (PreH26 : (0 <= column)) (PreH27 : (column < n)) (PreH28 : (0 <= carry)) (PreH29 : (carry <= 1)) (PreH30 : (0 <= row)) (PreH31 : (row <= 2)) (PreH32 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH33 : (AlphameticAllLetters n board )) (PreH34 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH35 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH36 : (AlphameticUsed n partial flags )) (PreH37 : (AlphameticProgress n board column row carry partial )) (PreH38 : ((Znth digit flags 0) = 0)),
  (IntArray.full used n flags )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
|--
  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (row = 2) ”
  &&  “ (letter = (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry )) ”
  &&  “ (next_carry = (sum ÷ n )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= 1) ”
  &&  “ (digit = (sum % ( n ) )) ”
  &&  “ (0 <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  (((digits + (letter * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i digits letter 0 n partial )
  **  (IntArray.full used n flags )
  **  (IntArray2.full letters 3 26 board )
.

Definition assign_addend_partial_solve_wit_20 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (row = 2)) (PreH13 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH14 : (0 <= letter)) (PreH15 : (letter < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH18 : (next_carry = (sum ÷ n ))) (PreH19 : (0 <= next_carry)) (PreH20 : (next_carry <= 1)) (PreH21 : (digit = (sum % ( n ) ))) (PreH22 : (0 <= digit)) (PreH23 : (digit < n)) (PreH24 : (1 <= n)) (PreH25 : (n <= 26)) (PreH26 : (0 <= column)) (PreH27 : (column < n)) (PreH28 : (0 <= carry)) (PreH29 : (carry <= 1)) (PreH30 : (0 <= row)) (PreH31 : (row <= 2)) (PreH32 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH33 : (AlphameticAllLetters n board )) (PreH34 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH35 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH36 : (AlphameticUsed n partial flags )) (PreH37 : (AlphameticProgress n board column row carry partial )) (PreH38 : ((Znth digit flags 0) = 0)),
  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n flags )
  **  (IntArray2.full letters 3 26 board )
|--
  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (row = 2) ”
  &&  “ (letter = (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry )) ”
  &&  “ (next_carry = (sum ÷ n )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= 1) ”
  &&  “ (digit = (sum % ( n ) )) ”
  &&  “ (0 <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  (((used + (digit * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i used digit 0 n flags )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray2.full letters 3 26 board )
.

Definition assign_addend_partial_solve_wit_21_pure :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (row = 2)) (PreH13 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH14 : (0 <= letter)) (PreH15 : (letter < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH18 : (next_carry = (sum ÷ n ))) (PreH19 : (0 <= next_carry)) (PreH20 : (next_carry <= 1)) (PreH21 : (digit = (sum % ( n ) ))) (PreH22 : (0 <= digit)) (PreH23 : (digit < n)) (PreH24 : (1 <= n)) (PreH25 : (n <= 26)) (PreH26 : (0 <= column)) (PreH27 : (column < n)) (PreH28 : (0 <= carry)) (PreH29 : (carry <= 1)) (PreH30 : (0 <= row)) (PreH31 : (row <= 2)) (PreH32 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH33 : (AlphameticAllLetters n board )) (PreH34 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH35 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH36 : (AlphameticUsed n partial flags )) (PreH37 : (AlphameticProgress n board column row carry partial )) (PreH38 : ((Znth digit flags 0) = 0)),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray2.full letters 3 26 board )
|--
  “ (AlphameticProgress n board (column - 1 ) 0 (sum ÷ n ) ((@replace_Znth Z) (letter) ((sum % ( n ) )) (partial)) ) ”
  &&  “ (AlphameticUsed n ((@replace_Znth Z) (letter) ((sum % ( n ) )) (partial)) ((@replace_Znth Z) ((sum % ( n ) )) (1) (flags)) ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) ((@replace_Znth Z) (letter) ((sum % ( n ) )) (partial)) ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) ((@replace_Znth Z) (letter) ((sum % ( n ) )) (partial)) ) ”
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit <= INT_MAX)) (PreH2 : (next_carry <= INT_MAX)) (PreH3 : (carry <= INT_MAX)) (PreH4 : (sum <= INT_MAX)) (PreH5 : (letter <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (column <= INT_MAX)) (PreH8 : (row <= INT_MAX)) (PreH9 : (digit >= INT_MIN)) (PreH10 : (next_carry >= INT_MIN)) (PreH11 : (carry >= INT_MIN)) (PreH12 : (sum >= INT_MIN)) (PreH13 : (letter >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (column >= INT_MIN)) (PreH16 : (row >= INT_MIN)) (PreH17 : (row = 2)) (PreH18 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH19 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH20 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH21 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH22 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH23 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH24 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH25 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH26 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH27 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH28 : (row = 2)) (PreH29 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH30 : (0 <= letter)) (PreH31 : (letter < n)) (PreH32 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH33 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH34 : (next_carry = (sum ÷ n ))) (PreH35 : (0 <= next_carry)) (PreH36 : (next_carry <= 1)) (PreH37 : (digit = (sum % ( n ) ))) (PreH38 : (0 <= digit)) (PreH39 : (digit < n)) (PreH40 : (1 <= n)) (PreH41 : (n <= 26)) (PreH42 : (0 <= column)) (PreH43 : (column < n)) (PreH44 : (0 <= carry)) (PreH45 : (carry <= 1)) (PreH46 : (0 <= row)) (PreH47 : (row <= 2)) (PreH48 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH49 : (AlphameticAllLetters n board )) (PreH50 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH51 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH52 : (AlphameticUsed n partial flags )) (PreH53 : (AlphameticProgress n board column row carry partial )) (PreH54 : ((Znth digit flags 0) = 0)),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray2.full letters 3 26 board )
|--
  “ ((@Forall Z) (Z.le ((-1))) ((@replace_Znth Z) (letter) ((sum % ( n ) )) (partial)) ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) ((@replace_Znth Z) (letter) ((sum % ( n ) )) (partial)) ) ”
  &&  “ (AlphameticUsed n ((@replace_Znth Z) (letter) ((sum % ( n ) )) (partial)) ((@replace_Znth Z) ((sum % ( n ) )) (1) (flags)) ) ”
  &&  “ (AlphameticProgress n board (column - 1 ) 0 (sum ÷ n ) ((@replace_Znth Z) (letter) ((sum % ( n ) )) (partial)) ) ”
).

Definition assign_addend_partial_solve_wit_21_pure_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit <= INT_MAX)) (PreH2 : (next_carry <= INT_MAX)) (PreH3 : (carry <= INT_MAX)) (PreH4 : (sum <= INT_MAX)) (PreH5 : (letter <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (column <= INT_MAX)) (PreH8 : (row <= INT_MAX)) (PreH9 : (digit >= INT_MIN)) (PreH10 : (next_carry >= INT_MIN)) (PreH11 : (carry >= INT_MIN)) (PreH12 : (sum >= INT_MIN)) (PreH13 : (letter >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (column >= INT_MIN)) (PreH16 : (row >= INT_MIN)) (PreH17 : (row = 2)) (PreH18 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH19 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH20 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH21 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH22 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH23 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH24 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH25 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH26 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH27 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH28 : (row = 2)) (PreH29 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH30 : (0 <= letter)) (PreH31 : (letter < n)) (PreH32 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH33 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH34 : (next_carry = (sum ÷ n ))) (PreH35 : (0 <= next_carry)) (PreH36 : (next_carry <= 1)) (PreH37 : (digit = (sum % ( n ) ))) (PreH38 : (0 <= digit)) (PreH39 : (digit < n)) (PreH40 : (1 <= n)) (PreH41 : (n <= 26)) (PreH42 : (0 <= column)) (PreH43 : (column < n)) (PreH44 : (0 <= carry)) (PreH45 : (carry <= 1)) (PreH46 : (0 <= row)) (PreH47 : (row <= 2)) (PreH48 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH49 : (AlphameticAllLetters n board )) (PreH50 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH51 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH52 : (AlphameticUsed n partial flags )) (PreH53 : (AlphameticProgress n board column row carry partial )) (PreH54 : ((Znth digit flags 0) = 0)),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray2.full letters 3 26 board )
|--
  “ ((@Forall Z) (Z.le ((-1))) ((@replace_Znth Z) (letter) ((sum % ( n ) )) (partial)) ) ”
.

Definition assign_addend_partial_solve_wit_21_pure_split_goal_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit <= INT_MAX)) (PreH2 : (next_carry <= INT_MAX)) (PreH3 : (carry <= INT_MAX)) (PreH4 : (sum <= INT_MAX)) (PreH5 : (letter <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (column <= INT_MAX)) (PreH8 : (row <= INT_MAX)) (PreH9 : (digit >= INT_MIN)) (PreH10 : (next_carry >= INT_MIN)) (PreH11 : (carry >= INT_MIN)) (PreH12 : (sum >= INT_MIN)) (PreH13 : (letter >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (column >= INT_MIN)) (PreH16 : (row >= INT_MIN)) (PreH17 : (row = 2)) (PreH18 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH19 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH20 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH21 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH22 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH23 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH24 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH25 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH26 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH27 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH28 : (row = 2)) (PreH29 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH30 : (0 <= letter)) (PreH31 : (letter < n)) (PreH32 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH33 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH34 : (next_carry = (sum ÷ n ))) (PreH35 : (0 <= next_carry)) (PreH36 : (next_carry <= 1)) (PreH37 : (digit = (sum % ( n ) ))) (PreH38 : (0 <= digit)) (PreH39 : (digit < n)) (PreH40 : (1 <= n)) (PreH41 : (n <= 26)) (PreH42 : (0 <= column)) (PreH43 : (column < n)) (PreH44 : (0 <= carry)) (PreH45 : (carry <= 1)) (PreH46 : (0 <= row)) (PreH47 : (row <= 2)) (PreH48 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH49 : (AlphameticAllLetters n board )) (PreH50 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH51 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH52 : (AlphameticUsed n partial flags )) (PreH53 : (AlphameticProgress n board column row carry partial )) (PreH54 : ((Znth digit flags 0) = 0)),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray2.full letters 3 26 board )
|--
  “ ((@Forall Z) (Z.ge ((n - 1 ))) ((@replace_Znth Z) (letter) ((sum % ( n ) )) (partial)) ) ”
.

Definition assign_addend_partial_solve_wit_21_pure_split_goal_3 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit <= INT_MAX)) (PreH2 : (next_carry <= INT_MAX)) (PreH3 : (carry <= INT_MAX)) (PreH4 : (sum <= INT_MAX)) (PreH5 : (letter <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (column <= INT_MAX)) (PreH8 : (row <= INT_MAX)) (PreH9 : (digit >= INT_MIN)) (PreH10 : (next_carry >= INT_MIN)) (PreH11 : (carry >= INT_MIN)) (PreH12 : (sum >= INT_MIN)) (PreH13 : (letter >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (column >= INT_MIN)) (PreH16 : (row >= INT_MIN)) (PreH17 : (row = 2)) (PreH18 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH19 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH20 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH21 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH22 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH23 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH24 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH25 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH26 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH27 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH28 : (row = 2)) (PreH29 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH30 : (0 <= letter)) (PreH31 : (letter < n)) (PreH32 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH33 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH34 : (next_carry = (sum ÷ n ))) (PreH35 : (0 <= next_carry)) (PreH36 : (next_carry <= 1)) (PreH37 : (digit = (sum % ( n ) ))) (PreH38 : (0 <= digit)) (PreH39 : (digit < n)) (PreH40 : (1 <= n)) (PreH41 : (n <= 26)) (PreH42 : (0 <= column)) (PreH43 : (column < n)) (PreH44 : (0 <= carry)) (PreH45 : (carry <= 1)) (PreH46 : (0 <= row)) (PreH47 : (row <= 2)) (PreH48 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH49 : (AlphameticAllLetters n board )) (PreH50 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH51 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH52 : (AlphameticUsed n partial flags )) (PreH53 : (AlphameticProgress n board column row carry partial )) (PreH54 : ((Znth digit flags 0) = 0)),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray2.full letters 3 26 board )
|--
  “ (AlphameticUsed n ((@replace_Znth Z) (letter) ((sum % ( n ) )) (partial)) ((@replace_Znth Z) ((sum % ( n ) )) (1) (flags)) ) ”
.

Definition assign_addend_partial_solve_wit_21_pure_split_goal_4 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (digit <= INT_MAX)) (PreH2 : (next_carry <= INT_MAX)) (PreH3 : (carry <= INT_MAX)) (PreH4 : (sum <= INT_MAX)) (PreH5 : (letter <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (column <= INT_MAX)) (PreH8 : (row <= INT_MAX)) (PreH9 : (digit >= INT_MIN)) (PreH10 : (next_carry >= INT_MIN)) (PreH11 : (carry >= INT_MIN)) (PreH12 : (sum >= INT_MIN)) (PreH13 : (letter >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (column >= INT_MIN)) (PreH16 : (row >= INT_MIN)) (PreH17 : (row = 2)) (PreH18 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH19 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH20 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH21 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH22 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH23 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH24 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH25 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH26 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH27 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH28 : (row = 2)) (PreH29 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH30 : (0 <= letter)) (PreH31 : (letter < n)) (PreH32 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH33 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH34 : (next_carry = (sum ÷ n ))) (PreH35 : (0 <= next_carry)) (PreH36 : (next_carry <= 1)) (PreH37 : (digit = (sum % ( n ) ))) (PreH38 : (0 <= digit)) (PreH39 : (digit < n)) (PreH40 : (1 <= n)) (PreH41 : (n <= 26)) (PreH42 : (0 <= column)) (PreH43 : (column < n)) (PreH44 : (0 <= carry)) (PreH45 : (carry <= 1)) (PreH46 : (0 <= row)) (PreH47 : (row <= 2)) (PreH48 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH49 : (AlphameticAllLetters n board )) (PreH50 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH51 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH52 : (AlphameticUsed n partial flags )) (PreH53 : (AlphameticProgress n board column row carry partial )) (PreH54 : ((Znth digit flags 0) = 0)),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letter" ) )) # Int  |-> letter)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "next_carry" ) )) # Int  |-> next_carry)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray2.full letters 3 26 board )
|--
  “ (AlphameticProgress n board (column - 1 ) 0 (sum ÷ n ) ((@replace_Znth Z) (letter) ((sum % ( n ) )) (partial)) ) ”
.

Definition assign_addend_partial_solve_wit_21_aux :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z)  `(Inhabited (@list Z)) (PreH1 : (row = 2)) (PreH2 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH3 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH4 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH8 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH9 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (row = 2)) (PreH13 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH14 : (0 <= letter)) (PreH15 : (letter < n)) (PreH16 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH17 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH18 : (next_carry = (sum ÷ n ))) (PreH19 : (0 <= next_carry)) (PreH20 : (next_carry <= 1)) (PreH21 : (digit = (sum % ( n ) ))) (PreH22 : (0 <= digit)) (PreH23 : (digit < n)) (PreH24 : (1 <= n)) (PreH25 : (n <= 26)) (PreH26 : (0 <= column)) (PreH27 : (column < n)) (PreH28 : (0 <= carry)) (PreH29 : (carry <= 1)) (PreH30 : (0 <= row)) (PreH31 : (row <= 2)) (PreH32 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH33 : (AlphameticAllLetters n board )) (PreH34 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH35 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH36 : (AlphameticUsed n partial flags )) (PreH37 : (AlphameticProgress n board column row carry partial )) (PreH38 : ((Znth digit flags 0) = 0)),
  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray2.full letters 3 26 board )
|--
  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ ((-1) <= (column - 1 )) ”
  &&  “ ((column - 1 ) < n) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= 1) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) ((@replace_Znth Z) (letter) (digit) (partial)) ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) ((@replace_Znth Z) (letter) (digit) (partial)) ) ”
  &&  “ (AlphameticUsed n ((@replace_Znth Z) (letter) (digit) (partial)) ((@replace_Znth Z) (digit) (1) (flags)) ) ”
  &&  “ (AlphameticProgress n board (column - 1 ) 0 next_carry ((@replace_Znth Z) (letter) (digit) (partial)) ) ”
  &&  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (row = 2) ”
  &&  “ (letter = (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry )) ”
  &&  “ (next_carry = (sum ÷ n )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= 1) ”
  &&  “ (digit = (sum % ( n ) )) ”
  &&  “ (0 <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
.

Definition assign_addend_partial_solve_wit_21 := assign_addend_partial_solve_wit_21_pure -> assign_addend_partial_solve_wit_21_aux.

Definition assign_addend_partial_solve_wit_22 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval = 0)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (1) (flags)) )
|--
  “ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate )) ”
  &&  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (row = 2) ”
  &&  “ (letter = (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry )) ”
  &&  “ (next_carry = (sum ÷ n )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= 1) ”
  &&  “ (digit = (sum % ( n ) )) ”
  &&  “ (0 <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  “ (retval = 0) ”
  &&  (((used + (digit * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i used digit 0 n ((@replace_Znth Z) (digit) (1) (flags)) )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
.

Definition assign_addend_partial_solve_wit_23 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (row: Z) (digits: Z) (used: Z) (letter: Z) (sum: Z) (next_carry: Z) (digit: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate ))) (PreH3 : (row = 2)) (PreH4 : (0 <= (Znth column (Znth 0 board inhabitant) 0))) (PreH5 : ((Znth column (Znth 0 board inhabitant) 0) < n)) (PreH6 : (0 <= (Znth column (Znth 1 board inhabitant) 0))) (PreH7 : ((Znth column (Znth 1 board inhabitant) 0) < n)) (PreH8 : (0 <= (Znth column (Znth 2 board inhabitant) 0))) (PreH9 : ((Znth column (Znth 2 board inhabitant) 0) < n)) (PreH10 : (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))))) (PreH11 : (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH12 : (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))))) (PreH13 : (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n)) (PreH14 : (row = 2)) (PreH15 : (letter = (Znth column (Znth 2 board inhabitant) 0))) (PreH16 : (0 <= letter)) (PreH17 : (letter < n)) (PreH18 : (((@Znth Z) (letter) (partial) ((-1))) = (-1))) (PreH19 : (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry ))) (PreH20 : (next_carry = (sum ÷ n ))) (PreH21 : (0 <= next_carry)) (PreH22 : (next_carry <= 1)) (PreH23 : (digit = (sum % ( n ) ))) (PreH24 : (0 <= digit)) (PreH25 : (digit < n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 26)) (PreH28 : (0 <= column)) (PreH29 : (column < n)) (PreH30 : (0 <= carry)) (PreH31 : (carry <= 1)) (PreH32 : (0 <= row)) (PreH33 : (row <= 2)) (PreH34 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH35 : (AlphameticAllLetters n board )) (PreH36 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH37 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH38 : (AlphameticUsed n partial flags )) (PreH39 : (AlphameticProgress n board column row carry partial )) (PreH40 : ((Znth digit flags 0) = 0)) (PreH41 : (retval = 0)),
  (IntArray.full used n ((@replace_Znth Z) (digit) (0) (((@replace_Znth Z) (digit) (1) (flags)))) )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n ((@replace_Znth Z) (letter) (digit) (partial)) )
|--
  “ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board ((@replace_Znth Z) (letter) (digit) (partial)) candidate )) ”
  &&  “ (row = 2) ”
  &&  “ (0 <= (Znth column (Znth 0 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 0 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 1 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 1 board inhabitant) 0) < n) ”
  &&  “ (0 <= (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ ((Znth column (Znth 2 board inhabitant) 0) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1)))) ”
  &&  “ (((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) < n) ”
  &&  “ (row = 2) ”
  &&  “ (letter = (Znth column (Znth 2 board inhabitant) 0)) ”
  &&  “ (0 <= letter) ”
  &&  “ (letter < n) ”
  &&  “ (((@Znth Z) (letter) (partial) ((-1))) = (-1)) ”
  &&  “ (sum = ((((@Znth Z) ((Znth column (Znth 0 board inhabitant) 0)) (partial) ((-1))) + ((@Znth Z) ((Znth column (Znth 1 board inhabitant) 0)) (partial) ((-1))) ) + carry )) ”
  &&  “ (next_carry = (sum ÷ n )) ”
  &&  “ (0 <= next_carry) ”
  &&  “ (next_carry <= 1) ”
  &&  “ (digit = (sum % ( n ) )) ”
  &&  “ (0 <= digit) ”
  &&  “ (digit < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  “ ((Znth digit flags 0) = 0) ”
  &&  “ (retval = 0) ”
  &&  (((digits + (letter * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i digits letter 0 n ((@replace_Znth Z) (letter) (digit) (partial)) )
  **  (IntArray.full used n ((@replace_Znth Z) (digit) (0) (((@replace_Znth Z) (digit) (1) (flags)))) )
  **  (IntArray2.full letters 3 26 board )
.

(*----- Function solve_column -----*)

Definition solve_column_safety_wit_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (digits: Z) (used: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 26)) (PreH3 : ((-1) <= column)) (PreH4 : (column < n)) (PreH5 : (0 <= carry)) (PreH6 : (carry <= 1)) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH8 : (AlphameticAllLetters n board )) (PreH9 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH10 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH11 : (AlphameticUsed n partial flags )) (PreH12 : (AlphameticProgress n board column 0 carry partial )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_column_safety_wit_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (digits: Z) (used: Z)  (PreH1 : (column < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : ((-1) <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH11 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH12 : (AlphameticUsed n partial flags )) (PreH13 : (AlphameticProgress n board column 0 carry partial )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_column_safety_wit_3 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (digits: Z) (used: Z)  (PreH1 : (column >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : ((-1) <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH11 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH12 : (AlphameticUsed n partial flags )) (PreH13 : (AlphameticProgress n board column 0 carry partial )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "used" ) )) # Ptr  |-> used)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_column_return_wit_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (digits: Z) (used: Z) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board partial final )) (PreH3 : (column >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : ((-1) <= column)) (PreH7 : (column < n)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 1)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column 0 carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
|--
  EX (final_2: (@list Z))  (final_flags_2: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (AlphameticCandidate n board partial final_2 ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final_2 )
  **  (IntArray.full used n final_flags_2 )
.

Definition solve_column_return_wit_2 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (digits: Z) (used: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate ))) (PreH3 : (column >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : ((-1) <= column)) (PreH7 : (column < n)) (PreH8 : (0 <= carry)) (PreH9 : (carry <= 1)) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH11 : (AlphameticAllLetters n board )) (PreH12 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH13 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH14 : (AlphameticUsed n partial flags )) (PreH15 : (AlphameticProgress n board column 0 carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
.

Definition solve_column_return_wit_3 :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (digits: Z) (used: Z)  (PreH1 : (carry <> 0)) (PreH2 : (column < 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : ((-1) <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH10 : (AlphameticAllLetters n board )) (PreH11 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH12 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH13 : (AlphameticUsed n partial flags )) (PreH14 : (AlphameticProgress n board column 0 carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (0 = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z)  (PreH1 : (carry <> 0)) (PreH2 : (column < 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : ((-1) <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH10 : (AlphameticAllLetters n board )) (PreH11 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH12 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH13 : (AlphameticUsed n partial flags )) (PreH14 : (AlphameticProgress n board column 0 carry partial )),
  TT && emp 
|--
  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  emp
).

Definition solve_column_return_wit_3_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z)  (PreH1 : (carry <> 0)) (PreH2 : (column < 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : ((-1) <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH10 : (AlphameticAllLetters n board )) (PreH11 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH12 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH13 : (AlphameticUsed n partial flags )) (PreH14 : (AlphameticProgress n board column 0 carry partial )),
  forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate ))
.

Definition solve_column_return_wit_4 :=
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (digits: Z) (used: Z)  (PreH1 : (carry = 0)) (PreH2 : (column < 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : ((-1) <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH10 : (AlphameticAllLetters n board )) (PreH11 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH12 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH13 : (AlphameticUsed n partial flags )) (PreH14 : (AlphameticProgress n board column 0 carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  EX (final: (@list Z))  (final_flags: (@list Z)) ,
  “ (1 = 1) ”
  &&  “ (AlphameticCandidate n board partial final ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags )
) \/
(
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z)  (PreH1 : (carry = 0)) (PreH2 : (column < 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : ((-1) <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH10 : (AlphameticAllLetters n board )) (PreH11 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH12 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH13 : (AlphameticUsed n partial flags )) (PreH14 : (AlphameticProgress n board column 0 carry partial )),
  TT && emp 
|--
  “ (AlphameticCandidate n board partial partial ) ”
  &&  emp
).

Definition solve_column_return_wit_4_split_goal_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (column: Z) (carry: Z)  (PreH1 : (carry = 0)) (PreH2 : (column < 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 26)) (PreH5 : ((-1) <= column)) (PreH6 : (column < n)) (PreH7 : (0 <= carry)) (PreH8 : (carry <= 1)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH10 : (AlphameticAllLetters n board )) (PreH11 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH12 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH13 : (AlphameticUsed n partial flags )) (PreH14 : (AlphameticProgress n board column 0 carry partial )),
  (AlphameticCandidate n board partial partial )
.

Definition solve_column_partial_solve_wit_1 :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (digits: Z) (used: Z)  (PreH1 : (column >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : ((-1) <= column)) (PreH5 : (column < n)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : ((@Forall Z) (Z.le ((-1))) partial )) (PreH11 : ((@Forall Z) (Z.ge ((n - 1 ))) partial )) (PreH12 : (AlphameticUsed n partial flags )) (PreH13 : (AlphameticProgress n board column 0 carry partial )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column 0 carry partial ) ”
  &&  “ (column >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column 0 carry partial ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )
.

(*----- Function solve_alphametic -----*)

Definition solve_alphametic_safety_wit_1 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (unique: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 26)) (PreH3 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH4 : (AlphameticAllLetters n board )) (PreH5 : (AlphameticSolution n board unique )) (PreH6 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "used" ) ) 26 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.undef_full digits n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_alphametic_safety_wit_2 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i < n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.seg digits 0 i partial )
  **  (IntArray.undef_seg digits i n )
  **  (IntArray.seg ( &( "used" ) ) 0 i flags )
  **  (IntArray.undef_seg ( &( "used" ) ) i 26 )
|--
  “ False ”
.

Definition solve_alphametic_safety_wit_3 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i = n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ False ”
.

Definition solve_alphametic_safety_wit_4 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i < n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.seg digits 0 i partial )
  **  (IntArray.undef_seg digits i n )
  **  (IntArray.seg ( &( "used" ) ) 0 i flags )
  **  (IntArray.undef_seg ( &( "used" ) ) i 26 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solve_alphametic_safety_wit_5 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i < n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.seg digits 0 i partial )
  **  (IntArray.undef_seg digits i n )
  **  (IntArray.seg ( &( "used" ) ) 0 i flags )
  **  (IntArray.undef_seg ( &( "used" ) ) i 26 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_alphametic_safety_wit_6 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i < n)),
  (IntArray.seg digits 0 (i + 1 ) ((@app Z) (partial) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg digits (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.seg ( &( "used" ) ) 0 i flags )
  **  (IntArray.undef_seg ( &( "used" ) ) i 26 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_alphametic_safety_wit_7 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i < n)),
  (IntArray.seg ( &( "used" ) ) 0 (i + 1 ) ((@app Z) (flags) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "used" ) ) (i + 1 ) 26 )
  **  (IntArray.seg digits 0 (i + 1 ) ((@app Z) (partial) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg digits (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full letters 3 26 board )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_alphametic_safety_wit_8 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i < n)),
  (IntArray.seg ( &( "used" ) ) 0 (i + 1 ) ((@app Z) (flags) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "used" ) ) (i + 1 ) 26 )
  **  (IntArray.seg digits 0 (i + 1 ) ((@app Z) (partial) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg digits (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full letters 3 26 board )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_alphametic_safety_wit_9 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i = n)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solve_alphametic_safety_wit_10 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i = n)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_alphametic_safety_wit_11 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i = n)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_alphametic_safety_wit_12 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i = n)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_alphametic_entail_wit_1 :=
(
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (unique: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 26)) (PreH3 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH4 : (AlphameticAllLetters n board )) (PreH5 : (AlphameticSolution n board unique )) (PreH6 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))),
  (IntArray.undef_full ( &( "used" ) ) 26 )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.undef_full digits n )
|--
  EX (partial: (@list Z))  (flags: (@list Z))  (unique_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ (AlphameticSolution n board unique_2 ) ”
  &&  “ forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique_2)) ”
  &&  “ ((@Forall Z) ((@eq Z) ((-1))) partial ) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) flags ) ”
  &&  “ (0 < n) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.seg digits 0 0 partial )
  **  (IntArray.undef_seg digits 0 n )
  **  (IntArray.seg ( &( "used" ) ) 0 0 flags )
  **  (IntArray.undef_seg ( &( "used" ) ) 0 26 )
) \/
(
forall (board: (@list (@list Z))) (n: Z) (unique: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 26)) (PreH3 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH4 : (AlphameticAllLetters n board )) (PreH5 : (AlphameticSolution n board unique )) (PreH6 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))),
  TT && emp 
|--
  EX (unique_2: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (AlphameticSolution n board unique_2 ) ”
  &&  “ forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique_2)) ”
  &&  “ ((@Forall Z) ((@eq Z) ((-1))) (@nil Z) ) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) (@nil Z) ) ”
  &&  “ (0 < n) ”
  &&  emp
).

Definition solve_alphametic_entail_wit_2 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i < n)),
  (IntArray.seg ( &( "used" ) ) 0 (i + 1 ) ((@app Z) (flags) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "used" ) ) (i + 1 ) 26 )
  **  (IntArray.seg digits 0 (i + 1 ) ((@app Z) (partial) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg digits (i + 1 ) n )
  **  (IntArray2.full letters 3 26 board )
|--
  (EX (partial_2: (@list Z))  (flags_2: (@list Z))  (unique_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ (AlphameticSolution n board unique_2 ) ”
  &&  “ forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique_2)) ”
  &&  “ ((@Forall Z) ((@eq Z) ((-1))) partial_2 ) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) flags_2 ) ”
  &&  “ ((i + 1 ) < n) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.seg digits 0 (i + 1 ) partial_2 )
  **  (IntArray.undef_seg digits (i + 1 ) n )
  **  (IntArray.seg ( &( "used" ) ) 0 (i + 1 ) flags_2 )
  **  (IntArray.undef_seg ( &( "used" ) ) (i + 1 ) 26 ))
  ||
  (EX (partial_2: (@list Z))  (flags_2: (@list Z))  (unique_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ (AlphameticSolution n board unique_2 ) ”
  &&  “ forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique_2)) ”
  &&  “ ((@Forall Z) ((@eq Z) ((-1))) partial_2 ) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) flags_2 ) ”
  &&  “ ((i + 1 ) = n) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial_2 )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags_2 )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 ))
.

Definition solve_alphametic_entail_wit_3_1 :=
(
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z)) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board partial final )) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : (AlphameticSolution n board unique )) (PreH11 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH12 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH13 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH14 : (i = n)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n final_flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  EX (final_2: (@list Z)) ,
  “ (AlphameticAnswer n board retval final_2 ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final_2 )
  **  (IntArray.undef_full ( &( "used" ) ) 26 )
) \/
(
forall (board: (@list (@list Z))) (n: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z)) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board partial final )) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : (AlphameticSolution n board unique )) (PreH11 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH12 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH13 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH14 : (i = n)),
  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n final_flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ (AlphameticAnswer n board 1 final ) ”
  &&  (IntArray.undef_full ( &( "used" ) ) 26 )
).

Definition solve_alphametic_entail_wit_3_1_split_goal_1 :=
forall (board: (@list (@list Z))) (n: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z)) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board partial final )) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : (AlphameticSolution n board unique )) (PreH11 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH12 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH13 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH14 : (i = n)),
  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n final_flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ (AlphameticAnswer n board 1 final ) ”
.

Definition solve_alphametic_entail_wit_3_1_split_goal_spatial :=
forall (board: (@list (@list Z))) (n: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z)) (retval: Z) (final: (@list Z)) (final_flags: (@list Z))  (PreH1 : (retval = 1)) (PreH2 : (AlphameticCandidate n board partial final )) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : (AlphameticSolution n board unique )) (PreH11 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH12 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH13 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH14 : (i = n)),
  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n final_flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  (IntArray.undef_full ( &( "used" ) ) 26 )
.

Definition solve_alphametic_entail_wit_3_2 :=
(
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate ))) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : (AlphameticSolution n board unique )) (PreH11 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH12 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH13 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH14 : (i = n)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  EX (final: (@list Z)) ,
  “ (AlphameticAnswer n board retval final ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.undef_full ( &( "used" ) ) 26 )
) \/
(
forall (board: (@list (@list Z))) (n: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate ))) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : (AlphameticSolution n board unique )) (PreH11 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH12 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH13 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH14 : (i = n)),
  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ (AlphameticAnswer n board 0 partial ) ”
  &&  (IntArray.undef_full ( &( "used" ) ) 26 )
).

Definition solve_alphametic_entail_wit_3_2_split_goal_1 :=
forall (board: (@list (@list Z))) (n: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate ))) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : (AlphameticSolution n board unique )) (PreH11 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH12 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH13 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH14 : (i = n)),
  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ (AlphameticAnswer n board 0 partial ) ”
.

Definition solve_alphametic_entail_wit_3_2_split_goal_spatial :=
forall (board: (@list (@list Z))) (n: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate ))) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : (AlphameticSolution n board unique )) (PreH11 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH12 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH13 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH14 : (i = n)),
  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  (IntArray.undef_full ( &( "used" ) ) 26 )
.

Definition solve_alphametic_return_wit_1 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (final: (@list Z)) (result: Z)  (PreH1 : (AlphameticAnswer n board result final )),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
|--
  EX (final_2: (@list Z)) ,
  “ (AlphameticAnswer n board result final_2 ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final_2 )
.

Definition solve_alphametic_partial_solve_wit_1 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i < n)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.seg digits 0 i partial )
  **  (IntArray.undef_seg digits i n )
  **  (IntArray.seg ( &( "used" ) ) 0 i flags )
  **  (IntArray.undef_seg ( &( "used" ) ) i 26 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ (AlphameticSolution n board unique ) ”
  &&  “ forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique)) ”
  &&  “ ((@Forall Z) ((@eq Z) ((-1))) partial ) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) flags ) ”
  &&  “ (i < n) ”
  &&  (((digits + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg digits (i + 1 ) n )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.seg digits 0 i partial )
  **  (IntArray.seg ( &( "used" ) ) 0 i flags )
  **  (IntArray.undef_seg ( &( "used" ) ) i 26 )
.

Definition solve_alphametic_partial_solve_wit_2 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i < n)),
  (IntArray.seg digits 0 (i + 1 ) ((@app Z) (partial) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg digits (i + 1 ) n )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.seg ( &( "used" ) ) 0 i flags )
  **  (IntArray.undef_seg ( &( "used" ) ) i 26 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ (AlphameticSolution n board unique ) ”
  &&  “ forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique)) ”
  &&  “ ((@Forall Z) ((@eq Z) ((-1))) partial ) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) flags ) ”
  &&  “ (i < n) ”
  &&  (((( &( "used" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "used" ) ) (i + 1 ) 26 )
  **  (IntArray.seg digits 0 (i + 1 ) ((@app Z) (partial) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg digits (i + 1 ) n )
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.seg ( &( "used" ) ) 0 i flags )
.

Definition solve_alphametic_partial_solve_wit_3_pure :=
(
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i = n)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ (AlphameticProgress n board (n - 1 ) 0 0 partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
) \/
(
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : (AlphameticSolution n board unique )) (PreH11 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH12 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH13 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH14 : (i = n)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board (n - 1 ) 0 0 partial ) ”
).

Definition solve_alphametic_partial_solve_wit_3_pure_split_goal_1 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : (AlphameticSolution n board unique )) (PreH11 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH12 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH13 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH14 : (i = n)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
.

Definition solve_alphametic_partial_solve_wit_3_pure_split_goal_2 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : (AlphameticSolution n board unique )) (PreH11 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH12 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH13 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH14 : (i = n)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
.

Definition solve_alphametic_partial_solve_wit_3_pure_split_goal_3 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : (AlphameticSolution n board unique )) (PreH11 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH12 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH13 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH14 : (i = n)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ (AlphameticUsed n partial flags ) ”
.

Definition solve_alphametic_partial_solve_wit_3_pure_split_goal_4 :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 26)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH9 : (AlphameticAllLetters n board )) (PreH10 : (AlphameticSolution n board unique )) (PreH11 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH12 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH13 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH14 : (i = n)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "digits" ) )) # Ptr  |-> digits)
  **  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ (AlphameticProgress n board (n - 1 ) 0 0 partial ) ”
.

Definition solve_alphametic_partial_solve_wit_3_aux :=
forall (board: (@list (@list Z))) (n: Z) (letters: Z) (digits: Z) (partial: (@list Z)) (flags: (@list Z)) (i: Z) (unique: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 26)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n)))) (PreH7 : (AlphameticAllLetters n board )) (PreH8 : (AlphameticSolution n board unique )) (PreH9 : forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique))) (PreH10 : ((@Forall Z) ((@eq Z) ((-1))) partial )) (PreH11 : ((@Forall Z) ((@eq Z) (0)) flags )) (PreH12 : (i = n)),
  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board (n - 1 ) 0 0 partial ) ”
  &&  “ (i >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ (AlphameticSolution n board unique ) ”
  &&  “ forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique)) ”
  &&  “ ((@Forall Z) ((@eq Z) ((-1))) partial ) ”
  &&  “ ((@Forall Z) ((@eq Z) (0)) flags ) ”
  &&  “ (i = n) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full (( &( "used" ) ) + (0 * sizeof(INT))) n flags )
  **  (IntArray.undef_seg (( &( "used" ) ) + (0 * sizeof(INT))) n 26 )
.

Definition solve_alphametic_partial_solve_wit_3 := solve_alphametic_partial_solve_wit_3_pure -> solve_alphametic_partial_solve_wit_3_aux.

Definition solve_column_implementation_entail_column_contract :=
forall (board: (@list (@list Z))) (partial: (@list Z)) (flags: (@list Z)) (n: Z) (letters: Z) (column: Z) (carry: Z) (digits: Z) (used: Z) ,
  (“ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column 0 carry partial ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags ))
|--
EX (board_2: (@list (@list Z))) (partial_2: (@list Z)) (flags_2: (@list Z)) ,
  (“ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board_2) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board_2) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board_2 ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial_2 ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial_2 ) ”
  &&  “ (AlphameticUsed n partial_2 flags_2 ) ”
  &&  “ (AlphameticProgress n board_2 column 0 carry partial_2 ) ”
  &&  (IntArray2.full letters 3 26 board_2 )
  **  (IntArray.full digits n partial_2 )
  **  (IntArray.full used n flags_2 ))
  **
  (ALL (retval: Z),
(orp
  (EX (final_2: (@list Z))  (final_flags_2: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (AlphameticCandidate n board_2 partial_2 final_2 ) ”
  &&  (IntArray2.full letters 3 26 board_2 )
  **  (IntArray.full digits n final_2 )
  **  (IntArray.full used n final_flags_2 ))
  (“ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board_2 partial_2 candidate )) ”
  &&  (IntArray2.full letters 3 26 board_2 )
  **  (IntArray.full digits n partial_2 )
  **  (IntArray.full used n flags_2 )))
  -*
(orp
  (EX (final: (@list Z))  (final_flags: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (AlphameticCandidate n board partial final ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags ))
  (“ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags ))))
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_assign_addend_safety_wit_1 : assign_addend_safety_wit_1.
Axiom proof_of_assign_addend_safety_wit_2 : assign_addend_safety_wit_2.
Axiom proof_of_assign_addend_safety_wit_3 : assign_addend_safety_wit_3.
Axiom proof_of_assign_addend_safety_wit_4 : assign_addend_safety_wit_4.
Axiom proof_of_assign_addend_safety_wit_5 : assign_addend_safety_wit_5.
Axiom proof_of_assign_addend_safety_wit_6 : assign_addend_safety_wit_6.
Axiom proof_of_assign_addend_safety_wit_7 : assign_addend_safety_wit_7.
Axiom proof_of_assign_addend_safety_wit_8 : assign_addend_safety_wit_8.
Axiom proof_of_assign_addend_safety_wit_9 : assign_addend_safety_wit_9.
Axiom proof_of_assign_addend_safety_wit_10 : assign_addend_safety_wit_10.
Axiom proof_of_assign_addend_safety_wit_11 : assign_addend_safety_wit_11.
Axiom proof_of_assign_addend_safety_wit_12 : assign_addend_safety_wit_12.
Axiom proof_of_assign_addend_safety_wit_13 : assign_addend_safety_wit_13.
Axiom proof_of_assign_addend_safety_wit_14 : assign_addend_safety_wit_14.
Axiom proof_of_assign_addend_safety_wit_15 : assign_addend_safety_wit_15.
Axiom proof_of_assign_addend_safety_wit_16 : assign_addend_safety_wit_16.
Axiom proof_of_assign_addend_safety_wit_17 : assign_addend_safety_wit_17.
Axiom proof_of_assign_addend_safety_wit_18 : assign_addend_safety_wit_18.
Axiom proof_of_assign_addend_safety_wit_19 : assign_addend_safety_wit_19.
Axiom proof_of_assign_addend_safety_wit_20 : assign_addend_safety_wit_20.
Axiom proof_of_assign_addend_safety_wit_21 : assign_addend_safety_wit_21.
Axiom proof_of_assign_addend_safety_wit_22 : assign_addend_safety_wit_22.
Axiom proof_of_assign_addend_safety_wit_23 : assign_addend_safety_wit_23.
Axiom proof_of_assign_addend_safety_wit_24 : assign_addend_safety_wit_24.
Axiom proof_of_assign_addend_safety_wit_25 : assign_addend_safety_wit_25.
Axiom proof_of_assign_addend_safety_wit_26 : assign_addend_safety_wit_26.
Axiom proof_of_assign_addend_safety_wit_27 : assign_addend_safety_wit_27.
Axiom proof_of_assign_addend_safety_wit_28 : assign_addend_safety_wit_28.
Axiom proof_of_assign_addend_safety_wit_29 : assign_addend_safety_wit_29.
Axiom proof_of_assign_addend_safety_wit_30 : assign_addend_safety_wit_30.
Axiom proof_of_assign_addend_safety_wit_31 : assign_addend_safety_wit_31.
Axiom proof_of_assign_addend_safety_wit_32 : assign_addend_safety_wit_32.
Axiom proof_of_assign_addend_safety_wit_33 : assign_addend_safety_wit_33.
Axiom proof_of_assign_addend_safety_wit_34 : assign_addend_safety_wit_34.
Axiom proof_of_assign_addend_safety_wit_35 : assign_addend_safety_wit_35.
Axiom proof_of_assign_addend_safety_wit_36 : assign_addend_safety_wit_36.
Axiom proof_of_assign_addend_safety_wit_37 : assign_addend_safety_wit_37.
Axiom proof_of_assign_addend_safety_wit_38 : assign_addend_safety_wit_38.
Axiom proof_of_assign_addend_safety_wit_39 : assign_addend_safety_wit_39.
Axiom proof_of_assign_addend_safety_wit_40 : assign_addend_safety_wit_40.
Axiom proof_of_assign_addend_safety_wit_41 : assign_addend_safety_wit_41.
Axiom proof_of_assign_addend_safety_wit_42 : assign_addend_safety_wit_42.
Axiom proof_of_assign_addend_safety_wit_43 : assign_addend_safety_wit_43.
Axiom proof_of_assign_addend_safety_wit_44 : assign_addend_safety_wit_44.
Axiom proof_of_assign_addend_entail_wit_1 : assign_addend_entail_wit_1.
Axiom proof_of_assign_addend_entail_wit_2 : assign_addend_entail_wit_2.
Axiom proof_of_assign_addend_entail_wit_3_1 : assign_addend_entail_wit_3_1.
Axiom proof_of_assign_addend_entail_wit_3_2 : assign_addend_entail_wit_3_2.
Axiom proof_of_assign_addend_entail_wit_4_1 : assign_addend_entail_wit_4_1.
Axiom proof_of_assign_addend_entail_wit_4_2 : assign_addend_entail_wit_4_2.
Axiom proof_of_assign_addend_entail_wit_5_1 : assign_addend_entail_wit_5_1.
Axiom proof_of_assign_addend_entail_wit_5_2 : assign_addend_entail_wit_5_2.
Axiom proof_of_assign_addend_entail_wit_6 : assign_addend_entail_wit_6.
Axiom proof_of_assign_addend_entail_wit_7 : assign_addend_entail_wit_7.
Axiom proof_of_assign_addend_entail_wit_8_1 : assign_addend_entail_wit_8_1.
Axiom proof_of_assign_addend_entail_wit_8_2 : assign_addend_entail_wit_8_2.
Axiom proof_of_assign_addend_entail_wit_9_1 : assign_addend_entail_wit_9_1.
Axiom proof_of_assign_addend_entail_wit_9_2 : assign_addend_entail_wit_9_2.
Axiom proof_of_assign_addend_return_wit_1 : assign_addend_return_wit_1.
Axiom proof_of_assign_addend_return_wit_2 : assign_addend_return_wit_2.
Axiom proof_of_assign_addend_return_wit_3 : assign_addend_return_wit_3.
Axiom proof_of_assign_addend_return_wit_4 : assign_addend_return_wit_4.
Axiom proof_of_assign_addend_return_wit_5 : assign_addend_return_wit_5.
Axiom proof_of_assign_addend_return_wit_6 : assign_addend_return_wit_6.
Axiom proof_of_assign_addend_return_wit_7 : assign_addend_return_wit_7.
Axiom proof_of_assign_addend_return_wit_8 : assign_addend_return_wit_8.
Axiom proof_of_assign_addend_return_wit_9 : assign_addend_return_wit_9.
Axiom proof_of_assign_addend_return_wit_10 : assign_addend_return_wit_10.
Axiom proof_of_assign_addend_partial_solve_wit_1 : assign_addend_partial_solve_wit_1.
Axiom proof_of_assign_addend_partial_solve_wit_2 : assign_addend_partial_solve_wit_2.
Axiom proof_of_assign_addend_partial_solve_wit_3_pure : assign_addend_partial_solve_wit_3_pure.
Axiom proof_of_assign_addend_partial_solve_wit_3 : assign_addend_partial_solve_wit_3.
Axiom proof_of_assign_addend_partial_solve_wit_4 : assign_addend_partial_solve_wit_4.
Axiom proof_of_assign_addend_partial_solve_wit_5 : assign_addend_partial_solve_wit_5.
Axiom proof_of_assign_addend_partial_solve_wit_6 : assign_addend_partial_solve_wit_6.
Axiom proof_of_assign_addend_partial_solve_wit_7_pure : assign_addend_partial_solve_wit_7_pure.
Axiom proof_of_assign_addend_partial_solve_wit_7 : assign_addend_partial_solve_wit_7.
Axiom proof_of_assign_addend_partial_solve_wit_8 : assign_addend_partial_solve_wit_8.
Axiom proof_of_assign_addend_partial_solve_wit_9 : assign_addend_partial_solve_wit_9.
Axiom proof_of_assign_addend_partial_solve_wit_10 : assign_addend_partial_solve_wit_10.
Axiom proof_of_assign_addend_partial_solve_wit_11 : assign_addend_partial_solve_wit_11.
Axiom proof_of_assign_addend_partial_solve_wit_12 : assign_addend_partial_solve_wit_12.
Axiom proof_of_assign_addend_partial_solve_wit_13 : assign_addend_partial_solve_wit_13.
Axiom proof_of_assign_addend_partial_solve_wit_14 : assign_addend_partial_solve_wit_14.
Axiom proof_of_assign_addend_partial_solve_wit_15 : assign_addend_partial_solve_wit_15.
Axiom proof_of_assign_addend_partial_solve_wit_16 : assign_addend_partial_solve_wit_16.
Axiom proof_of_assign_addend_partial_solve_wit_17_pure : assign_addend_partial_solve_wit_17_pure.
Axiom proof_of_assign_addend_partial_solve_wit_17 : assign_addend_partial_solve_wit_17.
Axiom proof_of_assign_addend_partial_solve_wit_18 : assign_addend_partial_solve_wit_18.
Axiom proof_of_assign_addend_partial_solve_wit_19 : assign_addend_partial_solve_wit_19.
Axiom proof_of_assign_addend_partial_solve_wit_20 : assign_addend_partial_solve_wit_20.
Axiom proof_of_assign_addend_partial_solve_wit_21_pure : assign_addend_partial_solve_wit_21_pure.
Axiom proof_of_assign_addend_partial_solve_wit_21 : assign_addend_partial_solve_wit_21.
Axiom proof_of_assign_addend_partial_solve_wit_22 : assign_addend_partial_solve_wit_22.
Axiom proof_of_assign_addend_partial_solve_wit_23 : assign_addend_partial_solve_wit_23.
Axiom proof_of_solve_column_safety_wit_1 : solve_column_safety_wit_1.
Axiom proof_of_solve_column_safety_wit_2 : solve_column_safety_wit_2.
Axiom proof_of_solve_column_safety_wit_3 : solve_column_safety_wit_3.
Axiom proof_of_solve_column_return_wit_1 : solve_column_return_wit_1.
Axiom proof_of_solve_column_return_wit_2 : solve_column_return_wit_2.
Axiom proof_of_solve_column_return_wit_3 : solve_column_return_wit_3.
Axiom proof_of_solve_column_return_wit_4 : solve_column_return_wit_4.
Axiom proof_of_solve_column_partial_solve_wit_1 : solve_column_partial_solve_wit_1.
Axiom proof_of_solve_alphametic_safety_wit_1 : solve_alphametic_safety_wit_1.
Axiom proof_of_solve_alphametic_safety_wit_2 : solve_alphametic_safety_wit_2.
Axiom proof_of_solve_alphametic_safety_wit_3 : solve_alphametic_safety_wit_3.
Axiom proof_of_solve_alphametic_safety_wit_4 : solve_alphametic_safety_wit_4.
Axiom proof_of_solve_alphametic_safety_wit_5 : solve_alphametic_safety_wit_5.
Axiom proof_of_solve_alphametic_safety_wit_6 : solve_alphametic_safety_wit_6.
Axiom proof_of_solve_alphametic_safety_wit_7 : solve_alphametic_safety_wit_7.
Axiom proof_of_solve_alphametic_safety_wit_8 : solve_alphametic_safety_wit_8.
Axiom proof_of_solve_alphametic_safety_wit_9 : solve_alphametic_safety_wit_9.
Axiom proof_of_solve_alphametic_safety_wit_10 : solve_alphametic_safety_wit_10.
Axiom proof_of_solve_alphametic_safety_wit_11 : solve_alphametic_safety_wit_11.
Axiom proof_of_solve_alphametic_safety_wit_12 : solve_alphametic_safety_wit_12.
Axiom proof_of_solve_alphametic_entail_wit_1 : solve_alphametic_entail_wit_1.
Axiom proof_of_solve_alphametic_entail_wit_2 : solve_alphametic_entail_wit_2.
Axiom proof_of_solve_alphametic_entail_wit_3_1 : solve_alphametic_entail_wit_3_1.
Axiom proof_of_solve_alphametic_entail_wit_3_2 : solve_alphametic_entail_wit_3_2.
Axiom proof_of_solve_alphametic_return_wit_1 : solve_alphametic_return_wit_1.
Axiom proof_of_solve_alphametic_partial_solve_wit_1 : solve_alphametic_partial_solve_wit_1.
Axiom proof_of_solve_alphametic_partial_solve_wit_2 : solve_alphametic_partial_solve_wit_2.
Axiom proof_of_solve_alphametic_partial_solve_wit_3_pure : solve_alphametic_partial_solve_wit_3_pure.
Axiom proof_of_solve_alphametic_partial_solve_wit_3 : solve_alphametic_partial_solve_wit_3.
Axiom proof_of_solve_column_implementation_entail_column_contract : solve_column_implementation_entail_column_contract.

End VC_Correct.
