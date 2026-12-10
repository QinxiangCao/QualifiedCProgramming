From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.strlen_word_lib.
Import StrlenLittleEndian strlen_word_lib.
Local Open Scope sac.

(*----- Function sl_load_word -----*)

Definition sl_load_word_entail_wit_1 :=
(
forall (s: Z) (capacity: Z) (bytes: (@list Z)) (p: Z)  (PreH1 : (0 <= s)) (PreH2 : (s <= (sl_addr (p)))) (PreH3 : (((sl_addr (p)) + 8 ) <= (s + capacity ))) (PreH4 : ((s + capacity ) <= UINT64_MAX)) (PreH5 : (((sl_addr (p)) % ( 8 ) ) = 0)),
  (UCharArray.full s capacity bytes )
|--
  EX (word: Z) ,
  “ (((@Zlength Z) (bytes)) = capacity) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= (sl_addr (p))) ”
  &&  “ (((sl_addr (p)) + 8 ) <= (s + capacity )) ”
  &&  “ ((s + capacity ) <= UINT64_MAX) ”
  &&  “ (((sl_addr (p)) % ( 8 ) ) = 0) ”
  &&  “ (0 <= word) ”
  &&  “ (word <= UINT64_MAX) ”
  &&  “ (sl_word_matches word bytes ((sl_addr (p)) - s ) ) ”
  &&  ((p) # UInt64  |-> word)
  **  (UCharArray.seg s 0 ((sl_addr (p)) - s ) ((@sublist Z) (0) (((sl_addr (p)) - s )) (bytes)) )
  **  (UCharArray.seg s (((sl_addr (p)) - s ) + 8 ) capacity ((@sublist Z) ((((sl_addr (p)) - s ) + 8 )) (capacity) (bytes)) )
) \/
(
forall (s: Z) (capacity: Z) (bytes: (@list Z)) (p: Z)  (PreH1 : (0 <= s)) (PreH2 : (s <= (sl_addr (p)))) (PreH3 : (((sl_addr (p)) + 8 ) <= (s + capacity ))) (PreH4 : ((s + capacity ) <= UINT64_MAX)) (PreH5 : (((sl_addr (p)) % ( 8 ) ) = 0)),
  (UCharArray.full s capacity bytes )
|--
  EX (word: Z) ,
  “ (((@Zlength Z) (bytes)) = capacity) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= (sl_addr (p))) ”
  &&  “ (((sl_addr (p)) + 8 ) <= (s + capacity )) ”
  &&  “ ((s + capacity ) <= UINT64_MAX) ”
  &&  “ (((sl_addr (p)) % ( 8 ) ) = 0) ”
  &&  “ (0 <= word) ”
  &&  “ (word <= UINT64_MAX) ”
  &&  “ (sl_word_matches word bytes ((sl_addr (p)) - s ) ) ”
  &&  ((p) # UInt64  |-> word)
  **  (UCharArray.seg s 0 ((sl_addr (p)) - s ) ((@sublist Z) (0) (((sl_addr (p)) - s )) (bytes)) )
  **  (UCharArray.seg s (((sl_addr (p)) - s ) + 8 ) capacity ((@sublist Z) ((((sl_addr (p)) - s ) + 8 )) (capacity) (bytes)) )
).

Definition sl_load_word_return_wit_1 :=
(
forall (s: Z) (capacity: Z) (bytes: (@list Z)) (p: Z) (word: Z)  (PreH1 : (((@Zlength Z) (bytes)) = capacity)) (PreH2 : (0 <= s)) (PreH3 : (s <= (sl_addr (p)))) (PreH4 : (((sl_addr (p)) + 8 ) <= (s + capacity ))) (PreH5 : ((s + capacity ) <= UINT64_MAX)) (PreH6 : (((sl_addr (p)) % ( 8 ) ) = 0)) (PreH7 : (0 <= word)) (PreH8 : (word <= UINT64_MAX)) (PreH9 : (sl_word_matches word bytes ((sl_addr (p)) - s ) )),
  ((p) # UInt64  |-> word)
  **  (UCharArray.seg s 0 ((sl_addr (p)) - s ) ((@sublist Z) (0) (((sl_addr (p)) - s )) (bytes)) )
  **  (UCharArray.seg s (((sl_addr (p)) - s ) + 8 ) capacity ((@sublist Z) ((((sl_addr (p)) - s ) + 8 )) (capacity) (bytes)) )
|--
  “ (sl_word_matches word bytes ((sl_addr (p)) - s ) ) ”
  &&  “ (0 <= word) ”
  &&  “ (word <= UINT64_MAX) ”
  &&  (UCharArray.full s capacity bytes )
) \/
(
forall (s: Z) (capacity: Z) (bytes: (@list Z)) (p: Z) (word: Z)  (PreH1 : (word <= UINT64_MAX)) (PreH2 : (word >= 0)) (PreH3 : (((@Zlength Z) (bytes)) = capacity)) (PreH4 : (0 <= s)) (PreH5 : (s <= (sl_addr (p)))) (PreH6 : (((sl_addr (p)) + 8 ) <= (s + capacity ))) (PreH7 : ((s + capacity ) <= UINT64_MAX)) (PreH8 : (((sl_addr (p)) % ( 8 ) ) = 0)) (PreH9 : (0 <= word)) (PreH10 : (word <= UINT64_MAX)) (PreH11 : (sl_word_matches word bytes ((sl_addr (p)) - s ) )),
  ((p) # UInt64  |-> word)
  **  (UCharArray.seg s 0 ((sl_addr (p)) - s ) ((@sublist Z) (0) (((sl_addr (p)) - s )) (bytes)) )
  **  (UCharArray.seg s (((sl_addr (p)) - s ) + 8 ) capacity ((@sublist Z) ((((sl_addr (p)) - s ) + 8 )) (capacity) (bytes)) )
|--
  (UCharArray.full s capacity bytes )
).

Definition sl_load_word_return_wit_1_split_goal_spatial :=
forall (s: Z) (capacity: Z) (bytes: (@list Z)) (p: Z) (word: Z)  (PreH1 : (word <= UINT64_MAX)) (PreH2 : (word >= 0)) (PreH3 : (((@Zlength Z) (bytes)) = capacity)) (PreH4 : (0 <= s)) (PreH5 : (s <= (sl_addr (p)))) (PreH6 : (((sl_addr (p)) + 8 ) <= (s + capacity ))) (PreH7 : ((s + capacity ) <= UINT64_MAX)) (PreH8 : (((sl_addr (p)) % ( 8 ) ) = 0)) (PreH9 : (0 <= word)) (PreH10 : (word <= UINT64_MAX)) (PreH11 : (sl_word_matches word bytes ((sl_addr (p)) - s ) )),
  ((p) # UInt64  |-> word)
  **  (UCharArray.seg s 0 ((sl_addr (p)) - s ) ((@sublist Z) (0) (((sl_addr (p)) - s )) (bytes)) )
  **  (UCharArray.seg s (((sl_addr (p)) - s ) + 8 ) capacity ((@sublist Z) ((((sl_addr (p)) - s ) + 8 )) (capacity) (bytes)) )
|--
  (UCharArray.full s capacity bytes )
.

(*----- Function sl_first_zero -----*)

Definition sl_first_zero_safety_wit_1 :=
forall (w: Z) (start: Z)  (PreH1 : (0 <= start)) (PreH2 : (start < 8)) (PreH3 : (0 <= w)) (PreH4 : (w <= UINT64_MAX)),
  ((( &( "i" ) )) # UInt64  |->_)
  **  ((( &( "w" ) )) # UInt64  |-> w)
  **  ((( &( "start" ) )) # UInt64  |-> start)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sl_first_zero_safety_wit_2 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i < start)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (0 <= i)) (PreH5 : (i <= start)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))),
  ((( &( "w" ) )) # UInt64  |-> w)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "v" ) )) # UInt64  |-> v)
|--
  “ (256 <> 0) ”
.

Definition sl_first_zero_safety_wit_3 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i < start)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (0 <= i)) (PreH5 : (i <= start)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))),
  ((( &( "w" ) )) # UInt64  |-> w)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "v" ) )) # UInt64  |-> v)
|--
  “ (256 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 256) ”
.

Definition sl_first_zero_safety_wit_4 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i < start)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (0 <= i)) (PreH5 : (i <= start)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))),
  ((( &( "w" ) )) # UInt64  |-> w)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "v" ) )) # UInt64  |-> (v ÷ 256 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sl_first_zero_safety_wit_5 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (0 <= start)) (PreH2 : (start < 8)) (PreH3 : (start <= i)) (PreH4 : (i <= 8)) (PreH5 : (0 <= w)) (PreH6 : (w <= UINT64_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT64_MAX)) (PreH9 : (v = (sl_suffix (w) (i)))) (PreH10 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  ((( &( "w" ) )) # UInt64  |-> w)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "v" ) )) # UInt64  |-> v)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition sl_first_zero_safety_wit_6 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i < 8)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (start <= i)) (PreH5 : (i <= 8)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))) (PreH11 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  ((( &( "w" ) )) # UInt64  |-> w)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "v" ) )) # UInt64  |-> v)
|--
  “ (256 <> 0) ”
.

Definition sl_first_zero_safety_wit_7 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i < 8)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (start <= i)) (PreH5 : (i <= 8)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))) (PreH11 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  ((( &( "w" ) )) # UInt64  |-> w)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "v" ) )) # UInt64  |-> v)
|--
  “ (256 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 256) ”
.

Definition sl_first_zero_safety_wit_8 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i < 8)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (start <= i)) (PreH5 : (i <= 8)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))) (PreH11 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  ((( &( "w" ) )) # UInt64  |-> w)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "v" ) )) # UInt64  |-> v)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sl_first_zero_safety_wit_9 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : ((v % ( 256 ) ) <> 0)) (PreH2 : (i < 8)) (PreH3 : (0 <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : (0 <= w)) (PreH8 : (w <= UINT64_MAX)) (PreH9 : (0 <= v)) (PreH10 : (v <= UINT64_MAX)) (PreH11 : (v = (sl_suffix (w) (i)))) (PreH12 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  ((( &( "w" ) )) # UInt64  |-> w)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "v" ) )) # UInt64  |-> v)
|--
  “ (256 <> 0) ”
.

Definition sl_first_zero_safety_wit_10 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : ((v % ( 256 ) ) <> 0)) (PreH2 : (i < 8)) (PreH3 : (0 <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : (0 <= w)) (PreH8 : (w <= UINT64_MAX)) (PreH9 : (0 <= v)) (PreH10 : (v <= UINT64_MAX)) (PreH11 : (v = (sl_suffix (w) (i)))) (PreH12 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  ((( &( "w" ) )) # UInt64  |-> w)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "v" ) )) # UInt64  |-> v)
|--
  “ (256 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 256) ”
.

Definition sl_first_zero_safety_wit_11 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : ((v % ( 256 ) ) <> 0)) (PreH2 : (i < 8)) (PreH3 : (0 <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : (0 <= w)) (PreH8 : (w <= UINT64_MAX)) (PreH9 : (0 <= v)) (PreH10 : (v <= UINT64_MAX)) (PreH11 : (v = (sl_suffix (w) (i)))) (PreH12 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  ((( &( "w" ) )) # UInt64  |-> w)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "v" ) )) # UInt64  |-> (v ÷ 256 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sl_first_zero_safety_wit_12 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i >= 8)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (start <= i)) (PreH5 : (i <= 8)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))) (PreH11 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  ((( &( "w" ) )) # UInt64  |-> w)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "v" ) )) # UInt64  |-> v)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition sl_first_zero_entail_wit_1 :=
(
forall (w: Z) (start: Z)  (PreH1 : (0 <= start)) (PreH2 : (start < 8)) (PreH3 : (0 <= w)) (PreH4 : (w <= UINT64_MAX)),
  TT && emp 
|--
  “ (0 <= start) ”
  &&  “ (start < 8) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= start) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= UINT64_MAX) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= UINT64_MAX) ”
  &&  “ (w = (sl_suffix (w) (0))) ”
  &&  emp
) \/
(
forall (w: Z) (start: Z)  (PreH1 : (0 <= start)) (PreH2 : (start < 8)) (PreH3 : (0 <= w)) (PreH4 : (w <= UINT64_MAX)),
  TT && emp 
|--
  “ (w = (sl_suffix (w) (0))) ”
  &&  emp
).

Definition sl_first_zero_entail_wit_1_split_goal_1 :=
forall (w: Z) (start: Z)  (PreH1 : (0 <= start)) (PreH2 : (start < 8)) (PreH3 : (0 <= w)) (PreH4 : (w <= UINT64_MAX)),
  (w = (sl_suffix (w) (0)))
.

Definition sl_first_zero_entail_wit_2 :=
(
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i < start)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (0 <= i)) (PreH5 : (i <= start)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))),
  TT && emp 
|--
  “ (0 <= start) ”
  &&  “ (start < 8) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= start) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= UINT64_MAX) ”
  &&  “ (0 <= (v ÷ 256 )) ”
  &&  “ ((v ÷ 256 ) <= UINT64_MAX) ”
  &&  “ ((v ÷ 256 ) = (sl_suffix (w) ((i + 1 )))) ”
  &&  emp
) \/
(
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i < start)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (0 <= i)) (PreH5 : (i <= start)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))),
  TT && emp 
|--
  “ ((v ÷ 256 ) = (sl_suffix (w) ((i + 1 )))) ”
  &&  “ ((v ÷ 256 ) <= UINT64_MAX) ”
  &&  “ (0 <= (v ÷ 256 )) ”
  &&  emp
).

Definition sl_first_zero_entail_wit_2_split_goal_1 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i < start)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (0 <= i)) (PreH5 : (i <= start)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))),
  ((v ÷ 256 ) = (sl_suffix (w) ((i + 1 ))))
.

Definition sl_first_zero_entail_wit_2_split_goal_2 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i < start)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (0 <= i)) (PreH5 : (i <= start)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))),
  ((v ÷ 256 ) <= UINT64_MAX)
.

Definition sl_first_zero_entail_wit_2_split_goal_3 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i < start)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (0 <= i)) (PreH5 : (i <= start)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))),
  (0 <= (v ÷ 256 ))
.

Definition sl_first_zero_entail_wit_3 :=
(
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i >= start)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (0 <= i)) (PreH5 : (i <= start)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))),
  TT && emp 
|--
  “ (0 <= start) ”
  &&  “ (start < 8) ”
  &&  “ (start <= i) ”
  &&  “ (i <= 8) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= UINT64_MAX) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= UINT64_MAX) ”
  &&  “ (v = (sl_suffix (w) (i))) ”
  &&  “ forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0)) ”
  &&  emp
) \/
(
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i >= start)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (0 <= i)) (PreH5 : (i <= start)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))),
  TT && emp 
|--
  “ forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0)) ”
  &&  emp
).

Definition sl_first_zero_entail_wit_3_split_goal_1 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i >= start)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (0 <= i)) (PreH5 : (i <= start)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))),
  forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))
.

Definition sl_first_zero_entail_wit_4 :=
(
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : ((v % ( 256 ) ) <> 0)) (PreH2 : (i < 8)) (PreH3 : (0 <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : (0 <= w)) (PreH8 : (w <= UINT64_MAX)) (PreH9 : (0 <= v)) (PreH10 : (v <= UINT64_MAX)) (PreH11 : (v = (sl_suffix (w) (i)))) (PreH12 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  TT && emp 
|--
  “ (0 <= start) ”
  &&  “ (start < 8) ”
  &&  “ (start <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 8) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= UINT64_MAX) ”
  &&  “ (0 <= (v ÷ 256 )) ”
  &&  “ ((v ÷ 256 ) <= UINT64_MAX) ”
  &&  “ ((v ÷ 256 ) = (sl_suffix (w) ((i + 1 )))) ”
  &&  “ forall (j : Z), (((start <= j) /\ (j < (i + 1 ))) -> ((sl_byte (w) (j)) <> 0)) ”
  &&  emp
) \/
(
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : ((v % ( 256 ) ) <> 0)) (PreH2 : (i < 8)) (PreH3 : (0 <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : (0 <= w)) (PreH8 : (w <= UINT64_MAX)) (PreH9 : (0 <= v)) (PreH10 : (v <= UINT64_MAX)) (PreH11 : (v = (sl_suffix (w) (i)))) (PreH12 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  TT && emp 
|--
  “ forall (j : Z), (((start <= j) /\ (j < (i + 1 ))) -> ((sl_byte (w) (j)) <> 0)) ”
  &&  “ ((v ÷ 256 ) = (sl_suffix (w) ((i + 1 )))) ”
  &&  “ ((v ÷ 256 ) <= UINT64_MAX) ”
  &&  “ (0 <= (v ÷ 256 )) ”
  &&  emp
).

Definition sl_first_zero_entail_wit_4_split_goal_1 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : ((v % ( 256 ) ) <> 0)) (PreH2 : (i < 8)) (PreH3 : (0 <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : (0 <= w)) (PreH8 : (w <= UINT64_MAX)) (PreH9 : (0 <= v)) (PreH10 : (v <= UINT64_MAX)) (PreH11 : (v = (sl_suffix (w) (i)))) (PreH12 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  forall (j : Z), (((start <= j) /\ (j < (i + 1 ))) -> ((sl_byte (w) (j)) <> 0))
.

Definition sl_first_zero_entail_wit_4_split_goal_2 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : ((v % ( 256 ) ) <> 0)) (PreH2 : (i < 8)) (PreH3 : (0 <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : (0 <= w)) (PreH8 : (w <= UINT64_MAX)) (PreH9 : (0 <= v)) (PreH10 : (v <= UINT64_MAX)) (PreH11 : (v = (sl_suffix (w) (i)))) (PreH12 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  ((v ÷ 256 ) = (sl_suffix (w) ((i + 1 ))))
.

Definition sl_first_zero_entail_wit_4_split_goal_3 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : ((v % ( 256 ) ) <> 0)) (PreH2 : (i < 8)) (PreH3 : (0 <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : (0 <= w)) (PreH8 : (w <= UINT64_MAX)) (PreH9 : (0 <= v)) (PreH10 : (v <= UINT64_MAX)) (PreH11 : (v = (sl_suffix (w) (i)))) (PreH12 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  ((v ÷ 256 ) <= UINT64_MAX)
.

Definition sl_first_zero_entail_wit_4_split_goal_4 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : ((v % ( 256 ) ) <> 0)) (PreH2 : (i < 8)) (PreH3 : (0 <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : (0 <= w)) (PreH8 : (w <= UINT64_MAX)) (PreH9 : (0 <= v)) (PreH10 : (v <= UINT64_MAX)) (PreH11 : (v = (sl_suffix (w) (i)))) (PreH12 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  (0 <= (v ÷ 256 ))
.

Definition sl_first_zero_return_wit_1 :=
(
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i >= 8)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (start <= i)) (PreH5 : (i <= 8)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))) (PreH11 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  TT && emp 
|--
  “ (sl_found w start 8 ) ”
  &&  emp
) \/
(
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i >= 8)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (start <= i)) (PreH5 : (i <= 8)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))) (PreH11 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  TT && emp 
|--
  “ (sl_found w start 8 ) ”
  &&  emp
).

Definition sl_first_zero_return_wit_1_split_goal_1 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : (i >= 8)) (PreH2 : (0 <= start)) (PreH3 : (start < 8)) (PreH4 : (start <= i)) (PreH5 : (i <= 8)) (PreH6 : (0 <= w)) (PreH7 : (w <= UINT64_MAX)) (PreH8 : (0 <= v)) (PreH9 : (v <= UINT64_MAX)) (PreH10 : (v = (sl_suffix (w) (i)))) (PreH11 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  (sl_found w start 8 )
.

Definition sl_first_zero_return_wit_2 :=
(
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : ((v % ( 256 ) ) = 0)) (PreH2 : (i < 8)) (PreH3 : (0 <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : (0 <= w)) (PreH8 : (w <= UINT64_MAX)) (PreH9 : (0 <= v)) (PreH10 : (v <= UINT64_MAX)) (PreH11 : (v = (sl_suffix (w) (i)))) (PreH12 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  TT && emp 
|--
  “ (sl_found w start i ) ”
  &&  emp
) \/
(
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : ((v % ( 256 ) ) = 0)) (PreH2 : (i < 8)) (PreH3 : (0 <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : (0 <= w)) (PreH8 : (w <= UINT64_MAX)) (PreH9 : (0 <= v)) (PreH10 : (v <= UINT64_MAX)) (PreH11 : (v = (sl_suffix (w) (i)))) (PreH12 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  TT && emp 
|--
  “ (sl_found w start i ) ”
  &&  emp
).

Definition sl_first_zero_return_wit_2_split_goal_1 :=
forall (w: Z) (start: Z) (i: Z) (v: Z)  (PreH1 : ((v % ( 256 ) ) = 0)) (PreH2 : (i < 8)) (PreH3 : (0 <= start)) (PreH4 : (start < 8)) (PreH5 : (start <= i)) (PreH6 : (i <= 8)) (PreH7 : (0 <= w)) (PreH8 : (w <= UINT64_MAX)) (PreH9 : (0 <= v)) (PreH10 : (v <= UINT64_MAX)) (PreH11 : (v = (sl_suffix (w) (i)))) (PreH12 : forall (j : Z), (((start <= j) /\ (j < i)) -> ((sl_byte (w) (j)) <> 0))),
  (sl_found w start i )
.

(*----- Function strlen_word -----*)

Definition strlen_word_safety_wit_1 :=
forall (capacity: Z) (m: (@list Z)) (s: Z)  (PreH1 : (0 <= s)) (PreH2 : ((s % ( 8 ) ) = 0)) (PreH3 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH4 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)),
  ((( &( "start" ) )) # UInt64  |->_)
  **  ((( &( "address" ) )) # UInt64  |-> (unsigned_last_nbits (s) (64)))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (ObjectString.store_string s capacity m )
|--
  “ (8 <> 0) ”
.

Definition strlen_word_safety_wit_2 :=
forall (capacity: Z) (m: (@list Z)) (s: Z)  (PreH1 : (0 <= s)) (PreH2 : ((s % ( 8 ) ) = 0)) (PreH3 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH4 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)),
  ((( &( "start" ) )) # UInt64  |->_)
  **  ((( &( "address" ) )) # UInt64  |-> (unsigned_last_nbits (s) (64)))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (ObjectString.store_string s capacity m )
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition strlen_word_safety_wit_3 :=
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z)  (PreH1 : (address = s)) (PreH2 : (start = 0)) (PreH3 : (0 <= s)) (PreH4 : ((s % ( 8 ) ) = 0)) (PreH5 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH6 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH7 : (s <= p)) (PreH8 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH9 : ((p % ( 8 ) ) = 0)) (PreH10 : (StrlenLittleEndian.valid_string m )),
  ((( &( "address" ) )) # UInt64  |-> address)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strlen_word_safety_wit_4 :=
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z) (retval: Z) (retval_2: Z)  (PreH1 : (sl_found retval start retval_2 )) (PreH2 : (sl_word_matches retval ((@app Z) (m) (((@cons Z) (0) (tail)))) ((sl_addr (p)) - s ) )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= UINT64_MAX)) (PreH5 : (address = s)) (PreH6 : (start = 0)) (PreH7 : (0 <= s)) (PreH8 : ((s % ( 8 ) ) = 0)) (PreH9 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH10 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH11 : (s <= p)) (PreH12 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH13 : ((p % ( 8 ) ) = 0)) (PreH14 : (StrlenLittleEndian.valid_string m )),
  ((( &( "k" ) )) # UInt64  |-> retval_2)
  **  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
  **  ((( &( "w" ) )) # UInt64  |-> retval)
  **  ((( &( "address" ) )) # UInt64  |-> address)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "p" ) )) # UInt64  |-> p)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition strlen_word_safety_wit_5 :=
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= 8)) (PreH2 : (sl_found retval start retval_2 )) (PreH3 : (sl_word_matches retval ((@app Z) (m) (((@cons Z) (0) (tail)))) ((sl_addr (p)) - s ) )) (PreH4 : (0 <= retval)) (PreH5 : (retval <= UINT64_MAX)) (PreH6 : (address = s)) (PreH7 : (start = 0)) (PreH8 : (0 <= s)) (PreH9 : ((s % ( 8 ) ) = 0)) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH14 : ((p % ( 8 ) ) = 0)) (PreH15 : (StrlenLittleEndian.valid_string m )),
  ((( &( "k" ) )) # UInt64  |-> retval_2)
  **  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
  **  ((( &( "w" ) )) # UInt64  |-> retval)
  **  ((( &( "address" ) )) # UInt64  |-> address)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "p" ) )) # UInt64  |-> p)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition strlen_word_safety_wit_6 :=
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= 8)) (PreH2 : (sl_found retval start retval_2 )) (PreH3 : (sl_word_matches retval ((@app Z) (m) (((@cons Z) (0) (tail)))) ((sl_addr (p)) - s ) )) (PreH4 : (0 <= retval)) (PreH5 : (retval <= UINT64_MAX)) (PreH6 : (address = s)) (PreH7 : (start = 0)) (PreH8 : (0 <= s)) (PreH9 : ((s % ( 8 ) ) = 0)) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH14 : ((p % ( 8 ) ) = 0)) (PreH15 : (StrlenLittleEndian.valid_string m )),
  ((( &( "k" ) )) # UInt64  |-> retval_2)
  **  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
  **  ((( &( "w" ) )) # UInt64  |-> retval)
  **  ((( &( "address" ) )) # UInt64  |-> address)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "p" ) )) # UInt64  |-> (unsigned_last_nbits ((p + 8 )) (64)))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strlen_word_entail_wit_1 :=
(
forall (capacity: Z) (m: (@list Z)) (s: Z)  (PreH1 : (0 <= s)) (PreH2 : ((s % ( 8 ) ) = 0)) (PreH3 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH4 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)),
  (ObjectString.store_string s capacity m )
|--
  EX (tail: (@list Z)) ,
  “ ((unsigned_last_nbits (s) (64)) = s) ”
  &&  “ (((unsigned_last_nbits (s) (64)) % ( 8 ) ) = 0) ”
  &&  “ (0 <= s) ”
  &&  “ ((s % ( 8 ) ) = 0) ”
  &&  “ ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity) ”
  &&  “ (s <= (unsigned_last_nbits (((unsigned_last_nbits (s) (64)) - ((unsigned_last_nbits (s) (64)) % ( 8 ) ) )) (64))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (s) (64)) - ((unsigned_last_nbits (s) (64)) % ( 8 ) ) )) (64)) <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR)))) ”
  &&  “ (((unsigned_last_nbits (((unsigned_last_nbits (s) (64)) - ((unsigned_last_nbits (s) (64)) % ( 8 ) ) )) (64)) % ( 8 ) ) = 0) ”
  &&  “ (StrlenLittleEndian.valid_string m ) ”
  &&  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
) \/
(
forall (capacity: Z) (m: (@list Z)) (s: Z)  (PreH1 : (0 <= s)) (PreH2 : ((s % ( 8 ) ) = 0)) (PreH3 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH4 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)),
  (ObjectString.store_string s capacity m )
|--
  EX (tail: (@list Z)) ,
  “ ((unsigned_last_nbits (s) (64)) = s) ”
  &&  “ (((unsigned_last_nbits (s) (64)) % ( 8 ) ) = 0) ”
  &&  “ (0 <= s) ”
  &&  “ ((s % ( 8 ) ) = 0) ”
  &&  “ ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity) ”
  &&  “ (s <= (unsigned_last_nbits (((unsigned_last_nbits (s) (64)) - ((unsigned_last_nbits (s) (64)) % ( 8 ) ) )) (64))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (s) (64)) - ((unsigned_last_nbits (s) (64)) % ( 8 ) ) )) (64)) <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR)))) ”
  &&  “ (((unsigned_last_nbits (((unsigned_last_nbits (s) (64)) - ((unsigned_last_nbits (s) (64)) % ( 8 ) ) )) (64)) % ( 8 ) ) = 0) ”
  &&  “ (StrlenLittleEndian.valid_string m ) ”
  &&  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
).

Definition strlen_word_entail_wit_2 :=
(
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= 8)) (PreH2 : (sl_found retval start retval_2 )) (PreH3 : (sl_word_matches retval ((@app Z) (m) (((@cons Z) (0) (tail)))) ((sl_addr (p)) - s ) )) (PreH4 : (0 <= retval)) (PreH5 : (retval <= UINT64_MAX)) (PreH6 : (address = s)) (PreH7 : (start = 0)) (PreH8 : (0 <= s)) (PreH9 : ((s % ( 8 ) ) = 0)) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH14 : ((p % ( 8 ) ) = 0)) (PreH15 : (StrlenLittleEndian.valid_string m )),
  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
|--
  EX (tail_2: (@list Z)) ,
  “ (address = s) ”
  &&  “ (0 = 0) ”
  &&  “ (0 <= s) ”
  &&  “ ((s % ( 8 ) ) = 0) ”
  &&  “ ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity) ”
  &&  “ (s <= (unsigned_last_nbits ((p + 8 )) (64))) ”
  &&  “ ((unsigned_last_nbits ((p + 8 )) (64)) <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR)))) ”
  &&  “ (((unsigned_last_nbits ((p + 8 )) (64)) % ( 8 ) ) = 0) ”
  &&  “ (StrlenLittleEndian.valid_string m ) ”
  &&  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail_2)))) )
) \/
(
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= 8)) (PreH2 : (sl_found retval start retval_2 )) (PreH3 : (sl_word_matches retval ((@app Z) (m) (((@cons Z) (0) (tail)))) ((sl_addr (p)) - s ) )) (PreH4 : (0 <= retval)) (PreH5 : (retval <= UINT64_MAX)) (PreH6 : (address = s)) (PreH7 : (start = 0)) (PreH8 : (0 <= s)) (PreH9 : ((s % ( 8 ) ) = 0)) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH14 : ((p % ( 8 ) ) = 0)) (PreH15 : (StrlenLittleEndian.valid_string m )),
  TT && emp 
|--
  “ (((unsigned_last_nbits ((p + 8 )) (64)) % ( 8 ) ) = 0) ”
  &&  “ ((unsigned_last_nbits ((p + 8 )) (64)) <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR)))) ”
  &&  “ (s <= (unsigned_last_nbits ((p + 8 )) (64))) ”
  &&  emp
).

Definition strlen_word_entail_wit_2_split_goal_1 :=
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= 8)) (PreH2 : (sl_found retval start retval_2 )) (PreH3 : (sl_word_matches retval ((@app Z) (m) (((@cons Z) (0) (tail)))) ((sl_addr (p)) - s ) )) (PreH4 : (0 <= retval)) (PreH5 : (retval <= UINT64_MAX)) (PreH6 : (address = s)) (PreH7 : (start = 0)) (PreH8 : (0 <= s)) (PreH9 : ((s % ( 8 ) ) = 0)) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH14 : ((p % ( 8 ) ) = 0)) (PreH15 : (StrlenLittleEndian.valid_string m )),
  (((unsigned_last_nbits ((p + 8 )) (64)) % ( 8 ) ) = 0)
.

Definition strlen_word_entail_wit_2_split_goal_2 :=
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= 8)) (PreH2 : (sl_found retval start retval_2 )) (PreH3 : (sl_word_matches retval ((@app Z) (m) (((@cons Z) (0) (tail)))) ((sl_addr (p)) - s ) )) (PreH4 : (0 <= retval)) (PreH5 : (retval <= UINT64_MAX)) (PreH6 : (address = s)) (PreH7 : (start = 0)) (PreH8 : (0 <= s)) (PreH9 : ((s % ( 8 ) ) = 0)) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH14 : ((p % ( 8 ) ) = 0)) (PreH15 : (StrlenLittleEndian.valid_string m )),
  ((unsigned_last_nbits ((p + 8 )) (64)) <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))
.

Definition strlen_word_entail_wit_2_split_goal_3 :=
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= 8)) (PreH2 : (sl_found retval start retval_2 )) (PreH3 : (sl_word_matches retval ((@app Z) (m) (((@cons Z) (0) (tail)))) ((sl_addr (p)) - s ) )) (PreH4 : (0 <= retval)) (PreH5 : (retval <= UINT64_MAX)) (PreH6 : (address = s)) (PreH7 : (start = 0)) (PreH8 : (0 <= s)) (PreH9 : ((s % ( 8 ) ) = 0)) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH14 : ((p % ( 8 ) ) = 0)) (PreH15 : (StrlenLittleEndian.valid_string m )),
  (s <= (unsigned_last_nbits ((p + 8 )) (64)))
.

Definition strlen_word_return_wit_1 :=
(
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 < 8)) (PreH2 : (sl_found retval start retval_2 )) (PreH3 : (sl_word_matches retval ((@app Z) (m) (((@cons Z) (0) (tail)))) ((sl_addr (p)) - s ) )) (PreH4 : (0 <= retval)) (PreH5 : (retval <= UINT64_MAX)) (PreH6 : (address = s)) (PreH7 : (start = 0)) (PreH8 : (0 <= s)) (PreH9 : ((s % ( 8 ) ) = 0)) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH14 : ((p % ( 8 ) ) = 0)) (PreH15 : (StrlenLittleEndian.valid_string m )),
  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits ((p + retval_2 )) (64)) - address )) (64)) = ((@Zlength Z) (m))) ”
  &&  (ObjectString.store_string s capacity m )
) \/
(
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 < 8)) (PreH2 : (sl_found retval start retval_2 )) (PreH3 : (sl_word_matches retval ((@app Z) (m) (((@cons Z) (0) (tail)))) ((sl_addr (p)) - s ) )) (PreH4 : (0 <= retval)) (PreH5 : (retval <= UINT64_MAX)) (PreH6 : (address = s)) (PreH7 : (start = 0)) (PreH8 : (0 <= s)) (PreH9 : ((s % ( 8 ) ) = 0)) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH14 : ((p % ( 8 ) ) = 0)) (PreH15 : (StrlenLittleEndian.valid_string m )),
  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits ((p + retval_2 )) (64)) - s )) (64)) = ((@Zlength Z) (m))) ”
  &&  (ObjectString.store_string s capacity m )
).

Definition strlen_word_return_wit_1_split_goal_1 :=
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 < 8)) (PreH2 : (sl_found retval start retval_2 )) (PreH3 : (sl_word_matches retval ((@app Z) (m) (((@cons Z) (0) (tail)))) ((sl_addr (p)) - s ) )) (PreH4 : (0 <= retval)) (PreH5 : (retval <= UINT64_MAX)) (PreH6 : (address = s)) (PreH7 : (start = 0)) (PreH8 : (0 <= s)) (PreH9 : ((s % ( 8 ) ) = 0)) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH14 : ((p % ( 8 ) ) = 0)) (PreH15 : (StrlenLittleEndian.valid_string m )),
  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits ((p + retval_2 )) (64)) - s )) (64)) = ((@Zlength Z) (m))) ”
.

Definition strlen_word_return_wit_1_split_goal_spatial :=
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 < 8)) (PreH2 : (sl_found retval start retval_2 )) (PreH3 : (sl_word_matches retval ((@app Z) (m) (((@cons Z) (0) (tail)))) ((sl_addr (p)) - s ) )) (PreH4 : (0 <= retval)) (PreH5 : (retval <= UINT64_MAX)) (PreH6 : (address = s)) (PreH7 : (start = 0)) (PreH8 : (0 <= s)) (PreH9 : ((s % ( 8 ) ) = 0)) (PreH10 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH11 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH12 : (s <= p)) (PreH13 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH14 : ((p % ( 8 ) ) = 0)) (PreH15 : (StrlenLittleEndian.valid_string m )),
  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
|--
  (ObjectString.store_string s capacity m )
.

Definition strlen_word_partial_solve_wit_1_pure :=
(
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z)  (PreH1 : (address = s)) (PreH2 : (start = 0)) (PreH3 : (0 <= s)) (PreH4 : ((s % ( 8 ) ) = 0)) (PreH5 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH6 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH7 : (s <= p)) (PreH8 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH9 : ((p % ( 8 ) ) = 0)) (PreH10 : (StrlenLittleEndian.valid_string m )),
  ((( &( "w" ) )) # UInt64  |->_)
  **  ((( &( "address" ) )) # UInt64  |-> address)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
|--
  “ (((sl_addr (p)) % ( 8 ) ) = 0) ”
  &&  “ (((sl_addr (p)) + 8 ) <= (s + capacity )) ”
  &&  “ (s <= (sl_addr (p))) ”
) \/
(
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z)  (PreH1 : (p <= UINT64_MAX)) (PreH2 : (start <= UINT64_MAX)) (PreH3 : (address <= UINT64_MAX)) (PreH4 : (p >= 0)) (PreH5 : (start >= 0)) (PreH6 : (address >= 0)) (PreH7 : (address = s)) (PreH8 : (start = 0)) (PreH9 : (0 <= s)) (PreH10 : ((s % ( 8 ) ) = 0)) (PreH11 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH12 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH13 : (s <= p)) (PreH14 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH15 : ((p % ( 8 ) ) = 0)) (PreH16 : (StrlenLittleEndian.valid_string m )),
  ((( &( "w" ) )) # UInt64  |->_)
  **  ((( &( "address" ) )) # UInt64  |-> address)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
|--
  “ (s <= (sl_addr (p))) ”
  &&  “ (((sl_addr (p)) + 8 ) <= (s + capacity )) ”
  &&  “ (((sl_addr (p)) % ( 8 ) ) = 0) ”
).

Definition strlen_word_partial_solve_wit_1_pure_split_goal_1 :=
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z)  (PreH1 : (p <= UINT64_MAX)) (PreH2 : (start <= UINT64_MAX)) (PreH3 : (address <= UINT64_MAX)) (PreH4 : (p >= 0)) (PreH5 : (start >= 0)) (PreH6 : (address >= 0)) (PreH7 : (address = s)) (PreH8 : (start = 0)) (PreH9 : (0 <= s)) (PreH10 : ((s % ( 8 ) ) = 0)) (PreH11 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH12 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH13 : (s <= p)) (PreH14 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH15 : ((p % ( 8 ) ) = 0)) (PreH16 : (StrlenLittleEndian.valid_string m )),
  ((( &( "w" ) )) # UInt64  |->_)
  **  ((( &( "address" ) )) # UInt64  |-> address)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
|--
  “ (s <= (sl_addr (p))) ”
.

Definition strlen_word_partial_solve_wit_1_pure_split_goal_2 :=
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z)  (PreH1 : (p <= UINT64_MAX)) (PreH2 : (start <= UINT64_MAX)) (PreH3 : (address <= UINT64_MAX)) (PreH4 : (p >= 0)) (PreH5 : (start >= 0)) (PreH6 : (address >= 0)) (PreH7 : (address = s)) (PreH8 : (start = 0)) (PreH9 : (0 <= s)) (PreH10 : ((s % ( 8 ) ) = 0)) (PreH11 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH12 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH13 : (s <= p)) (PreH14 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH15 : ((p % ( 8 ) ) = 0)) (PreH16 : (StrlenLittleEndian.valid_string m )),
  ((( &( "w" ) )) # UInt64  |->_)
  **  ((( &( "address" ) )) # UInt64  |-> address)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
|--
  “ (((sl_addr (p)) + 8 ) <= (s + capacity )) ”
.

Definition strlen_word_partial_solve_wit_1_pure_split_goal_3 :=
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z)  (PreH1 : (p <= UINT64_MAX)) (PreH2 : (start <= UINT64_MAX)) (PreH3 : (address <= UINT64_MAX)) (PreH4 : (p >= 0)) (PreH5 : (start >= 0)) (PreH6 : (address >= 0)) (PreH7 : (address = s)) (PreH8 : (start = 0)) (PreH9 : (0 <= s)) (PreH10 : ((s % ( 8 ) ) = 0)) (PreH11 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH12 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH13 : (s <= p)) (PreH14 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH15 : ((p % ( 8 ) ) = 0)) (PreH16 : (StrlenLittleEndian.valid_string m )),
  ((( &( "w" ) )) # UInt64  |->_)
  **  ((( &( "address" ) )) # UInt64  |-> address)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "start" ) )) # UInt64  |-> start)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
|--
  “ (((sl_addr (p)) % ( 8 ) ) = 0) ”
.

Definition strlen_word_partial_solve_wit_1_aux :=
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z)  (PreH1 : (address = s)) (PreH2 : (start = 0)) (PreH3 : (0 <= s)) (PreH4 : ((s % ( 8 ) ) = 0)) (PreH5 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH6 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH7 : (s <= p)) (PreH8 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH9 : ((p % ( 8 ) ) = 0)) (PreH10 : (StrlenLittleEndian.valid_string m )),
  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
|--
  “ (0 <= s) ”
  &&  “ (s <= (sl_addr (p))) ”
  &&  “ (((sl_addr (p)) + 8 ) <= (s + capacity )) ”
  &&  “ ((s + capacity ) <= UINT64_MAX) ”
  &&  “ (((sl_addr (p)) % ( 8 ) ) = 0) ”
  &&  “ (address = s) ”
  &&  “ (start = 0) ”
  &&  “ (0 <= s) ”
  &&  “ ((s % ( 8 ) ) = 0) ”
  &&  “ ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity) ”
  &&  “ (s <= p) ”
  &&  “ (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR)))) ”
  &&  “ ((p % ( 8 ) ) = 0) ”
  &&  “ (StrlenLittleEndian.valid_string m ) ”
  &&  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
.

Definition strlen_word_partial_solve_wit_1 := strlen_word_partial_solve_wit_1_pure -> strlen_word_partial_solve_wit_1_aux.

Definition strlen_word_partial_solve_wit_2 :=
forall (capacity: Z) (m: (@list Z)) (s: Z) (tail: (@list Z)) (address: Z) (start: Z) (p: Z) (retval: Z)  (PreH1 : (sl_word_matches retval ((@app Z) (m) (((@cons Z) (0) (tail)))) ((sl_addr (p)) - s ) )) (PreH2 : (0 <= retval)) (PreH3 : (retval <= UINT64_MAX)) (PreH4 : (address = s)) (PreH5 : (start = 0)) (PreH6 : (0 <= s)) (PreH7 : ((s % ( 8 ) ) = 0)) (PreH8 : ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX)) (PreH9 : ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity)) (PreH10 : (s <= p)) (PreH11 : (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR))))) (PreH12 : ((p % ( 8 ) ) = 0)) (PreH13 : (StrlenLittleEndian.valid_string m )),
  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
|--
  “ (0 <= start) ”
  &&  “ (start < 8) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT64_MAX) ”
  &&  “ (sl_word_matches retval ((@app Z) (m) (((@cons Z) (0) (tail)))) ((sl_addr (p)) - s ) ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT64_MAX) ”
  &&  “ (address = s) ”
  &&  “ (start = 0) ”
  &&  “ (0 <= s) ”
  &&  “ ((s % ( 8 ) ) = 0) ”
  &&  “ ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity) ”
  &&  “ (s <= p) ”
  &&  “ (p <= (s + (((@Zlength Z) (m)) * sizeof(UCHAR)))) ”
  &&  “ ((p % ( 8 ) ) = 0) ”
  &&  “ (StrlenLittleEndian.valid_string m ) ”
  &&  (UCharArray.full s capacity ((@app Z) (m) (((@cons Z) (0) (tail)))) )
.

(* Shallow FunAssertion specs for strlen_word. *)
Definition strlen_word_sig : FuncSig := ([ * u8], u64)%ctype.

Definition strlen_word_capacity_spec : Spec strlen_word_sig :=
  fun F =>
ALL (capacity: Z),
ALL (m: (@list Z)),
HoareFun ([ * u8], u64)%ctype
  (fun s =>
  (“ (0 <= s) ”
  &&  “ ((s % ( 8 ) ) = 0) ”
  &&  “ ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity) ”
  &&  (ObjectString.store_string s capacity m )))
  (fun s retval =>
  (“ (retval = ((@Zlength Z) (m))) ”
  &&  (ObjectString.store_string s capacity m )))
  F.

Definition strlen_word_exact_spec : Spec strlen_word_sig :=
  fun F =>
ALL (m: (@list Z)),
HoareFun ([ * u8], u64)%ctype
  (fun s =>
  (“ (0 <= s) ”
  &&  “ ((s % ( 8 ) ) = 0) ”
  &&  “ ((s + ((((@Zlength Z) (m)) + 1 ) * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= (((@Zlength Z) (m)) + 1 )) ”
  &&  (ObjectString.store_string_exact s m )))
  (fun s retval =>
  (“ (retval = ((@Zlength Z) (m))) ”
  &&  (ObjectString.store_string_exact s m )))
  F.

Definition strlen_word_capacity_spec_entail_exact_spec :=
forall (m: (@list Z)) (s: Z) ,
  (“ (0 <= s) ”
  &&  “ ((s % ( 8 ) ) = 0) ”
  &&  “ ((s + ((((@Zlength Z) (m)) + 1 ) * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= (((@Zlength Z) (m)) + 1 )) ”
  &&  (ObjectString.store_string_exact s m ))
|--
EX (capacity: Z) (m_2: (@list Z)) ,
  (“ (0 <= s) ”
  &&  “ ((s % ( 8 ) ) = 0) ”
  &&  “ ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((8 * ((((@Zlength Z) (m_2)) ÷ 8 ) + 1 ) ) <= capacity) ”
  &&  (ObjectString.store_string s capacity m_2 ))
  **
  (ALL (retval: Z),
  (“ (retval = ((@Zlength Z) (m_2))) ”
  &&  (ObjectString.store_string s capacity m_2 ))
  -*
  (“ (retval = ((@Zlength Z) (m))) ”
  &&  (ObjectString.store_string_exact s m )))
.

Module Type VC_Correct.


Axiom proof_of_sl_load_word_entail_wit_1 : sl_load_word_entail_wit_1.
Axiom proof_of_sl_load_word_return_wit_1 : sl_load_word_return_wit_1.
Axiom proof_of_sl_first_zero_safety_wit_1 : sl_first_zero_safety_wit_1.
Axiom proof_of_sl_first_zero_safety_wit_2 : sl_first_zero_safety_wit_2.
Axiom proof_of_sl_first_zero_safety_wit_3 : sl_first_zero_safety_wit_3.
Axiom proof_of_sl_first_zero_safety_wit_4 : sl_first_zero_safety_wit_4.
Axiom proof_of_sl_first_zero_safety_wit_5 : sl_first_zero_safety_wit_5.
Axiom proof_of_sl_first_zero_safety_wit_6 : sl_first_zero_safety_wit_6.
Axiom proof_of_sl_first_zero_safety_wit_7 : sl_first_zero_safety_wit_7.
Axiom proof_of_sl_first_zero_safety_wit_8 : sl_first_zero_safety_wit_8.
Axiom proof_of_sl_first_zero_safety_wit_9 : sl_first_zero_safety_wit_9.
Axiom proof_of_sl_first_zero_safety_wit_10 : sl_first_zero_safety_wit_10.
Axiom proof_of_sl_first_zero_safety_wit_11 : sl_first_zero_safety_wit_11.
Axiom proof_of_sl_first_zero_safety_wit_12 : sl_first_zero_safety_wit_12.
Axiom proof_of_sl_first_zero_entail_wit_1 : sl_first_zero_entail_wit_1.
Axiom proof_of_sl_first_zero_entail_wit_2 : sl_first_zero_entail_wit_2.
Axiom proof_of_sl_first_zero_entail_wit_3 : sl_first_zero_entail_wit_3.
Axiom proof_of_sl_first_zero_entail_wit_4 : sl_first_zero_entail_wit_4.
Axiom proof_of_sl_first_zero_return_wit_1 : sl_first_zero_return_wit_1.
Axiom proof_of_sl_first_zero_return_wit_2 : sl_first_zero_return_wit_2.
Axiom proof_of_strlen_word_safety_wit_1 : strlen_word_safety_wit_1.
Axiom proof_of_strlen_word_safety_wit_2 : strlen_word_safety_wit_2.
Axiom proof_of_strlen_word_safety_wit_3 : strlen_word_safety_wit_3.
Axiom proof_of_strlen_word_safety_wit_4 : strlen_word_safety_wit_4.
Axiom proof_of_strlen_word_safety_wit_5 : strlen_word_safety_wit_5.
Axiom proof_of_strlen_word_safety_wit_6 : strlen_word_safety_wit_6.
Axiom proof_of_strlen_word_entail_wit_1 : strlen_word_entail_wit_1.
Axiom proof_of_strlen_word_entail_wit_2 : strlen_word_entail_wit_2.
Axiom proof_of_strlen_word_return_wit_1 : strlen_word_return_wit_1.
Axiom proof_of_strlen_word_partial_solve_wit_1_pure : strlen_word_partial_solve_wit_1_pure.
Axiom proof_of_strlen_word_partial_solve_wit_1 : strlen_word_partial_solve_wit_1.
Axiom proof_of_strlen_word_partial_solve_wit_2 : strlen_word_partial_solve_wit_2.
Axiom proof_of_strlen_word_capacity_spec_entail_exact_spec : strlen_word_capacity_spec_entail_exact_spec.

End VC_Correct.
