From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2058 Require Import harbor_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2058 Require Import harbor_c_program_spec.
Import harbor_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2058.harbor_lib.
Local Open Scope sac_scope.

(*----- Function harbor -----*)

Definition harbor_safety_wit_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= total)) (PreH4 : (total <= 300000)) (PreH5 : (Pre n total st se pt co )) (PreH6 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH7 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((((1 <= ((@Znth Z) (p) (pt) (0))) /\ (((@Znth Z) (p) (pt) (0)) <= 1000000000)) /\ (1 <= ((@Znth Z) (p) (co) (0)))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH8 : forall (b : Z), (((0 <= b) /\ (b <= n)) -> ((0 <= ((@Znth Z) (b) (se) (0))) /\ (((@Znth Z) (b) (se) (0)) <= total)))),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.undef_full frequency 100001 )
  **  (IntArray.undef_full answer n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition harbor_safety_wit_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= total)) (PreH4 : (total <= 300000)) (PreH5 : (Pre n total st se pt co )) (PreH6 : (0 <= c)) (PreH7 : (c <= 100001)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg frequency 0 c fl )
  **  (IntArray.undef_seg frequency c 100001 )
  **  (IntArray.undef_full answer n )
|--
  “ (100000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100000) ”
.

Definition harbor_safety_wit_3 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (c <= 100000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (Pre n total st se pt co )) (PreH7 : (0 <= c)) (PreH8 : (c <= 100001)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg frequency 0 c fl )
  **  (IntArray.undef_seg frequency c 100001 )
  **  (IntArray.undef_full answer n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition harbor_safety_wit_4 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (c <= 100000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (Pre n total st se pt co )) (PreH7 : (0 <= c)) (PreH8 : (c <= 100001)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  (IntArray.seg frequency 0 (c + 1 ) ((@app Z) (fl) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (c + 1 ) 100001 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.undef_full answer n )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition harbor_safety_wit_5 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (c <= 100000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (Pre n total st se pt co )) (PreH7 : (0 <= c)) (PreH8 : (c <= 100001)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  (IntArray.seg frequency 0 (c + 1 ) ((@app Z) (fl) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (c + 1 ) 100001 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.undef_full answer n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition harbor_safety_wit_6 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (c > 100000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (Pre n total st se pt co )) (PreH7 : (0 <= c)) (PreH8 : (c <= 100001)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  ((( &( "boat" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg frequency 0 c fl )
  **  (IntArray.undef_seg frequency c 100001 )
  **  (IntArray.undef_full answer n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition harbor_safety_wit_7 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (c > 100000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (Pre n total st se pt co )) (PreH7 : (0 <= c)) (PreH8 : (c <= 100001)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  ((( &( "head" ) )) # Int  |->_)
  **  ((( &( "boat" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg frequency 0 c fl )
  **  (IntArray.undef_seg frequency c 100001 )
  **  (IntArray.undef_full answer n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition harbor_safety_wit_8 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (c > 100000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (Pre n total st se pt co )) (PreH7 : (0 <= c)) (PreH8 : (c <= 100001)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  ((( &( "tail" ) )) # Int  |->_)
  **  ((( &( "head" ) )) # Int  |-> 0)
  **  ((( &( "boat" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg frequency 0 c fl )
  **  (IntArray.undef_seg frequency c 100001 )
  **  (IntArray.undef_full answer n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition harbor_safety_wit_9 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (c > 100000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (Pre n total st se pt co )) (PreH7 : (0 <= c)) (PreH8 : (c <= 100001)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  ((( &( "distinct" ) )) # Int  |->_)
  **  ((( &( "tail" ) )) # Int  |-> 0)
  **  ((( &( "head" ) )) # Int  |-> 0)
  **  ((( &( "boat" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg frequency 0 c fl )
  **  (IntArray.undef_seg frequency c 100001 )
  **  (IntArray.undef_full answer n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition harbor_safety_wit_10 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (distinct: Z)  (PreH1 : (boat < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat <= n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (tail <= total)) (PreH15 : (tail = ((@Znth Z) (boat) (se) (0)))) (PreH16 : (0 <= distinct)) (PreH17 : (distinct <= (tail - head ))) (PreH18 : (CountryWindow co fl head tail distinct )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH20 : ((boat = 0) -> (head = 0))) (PreH21 : ((0 < boat) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) ((boat - 1 )) (st) (0)) - 86400 ))))) (PreH22 : (HarborAnswers st pt co al boat )),
  ((( &( "limit" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((boat + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (boat + 1 )) ”
.

Definition harbor_safety_wit_11 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (distinct: Z)  (PreH1 : (boat < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat <= n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (tail <= total)) (PreH15 : (tail = ((@Znth Z) (boat) (se) (0)))) (PreH16 : (0 <= distinct)) (PreH17 : (distinct <= (tail - head ))) (PreH18 : (CountryWindow co fl head tail distinct )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH20 : ((boat = 0) -> (head = 0))) (PreH21 : ((0 < boat) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) ((boat - 1 )) (st) (0)) - 86400 ))))) (PreH22 : (HarborAnswers st pt co al boat )),
  ((( &( "limit" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition harbor_safety_wit_12 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : (tail < limit)) (PreH2 : (1 <= nation)) (PreH3 : (nation <= 100000)) (PreH4 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= total)) (PreH8 : (total <= 300000)) (PreH9 : (c = 100001)) (PreH10 : (Pre n total st se pt co )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH12 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH13 : (0 <= boat)) (PreH14 : (boat < n)) (PreH15 : (0 <= head)) (PreH16 : (head <= tail)) (PreH17 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH18 : (tail <= limit)) (PreH19 : (limit <= total)) (PreH20 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH21 : (0 <= distinct)) (PreH22 : (distinct <= (tail - head ))) (PreH23 : (CountryWindow co fl head tail distinct )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH26 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition harbor_safety_wit_13 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) = 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((distinct + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (distinct + 1 )) ”
.

Definition harbor_safety_wit_14 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) = 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition harbor_safety_wit_15 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) = 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> (distinct + 1 ))
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (((Znth nation fl 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth nation fl 0) + 1 )) ”
.

Definition harbor_safety_wit_16 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) = 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> (distinct + 1 ))
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition harbor_safety_wit_17 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) <> 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (((Znth nation fl 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth nation fl 0) + 1 )) ”
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) <> 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (((Znth nation fl 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth nation fl 0) + 1 )) ”
).

Definition harbor_safety_wit_17_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) <> 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (((Znth nation fl 0) + 1 ) <= INT_MAX) ”
.

Definition harbor_safety_wit_17_split_goal_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) <> 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((INT_MIN) <= ((Znth nation fl 0) + 1 )) ”
.

Definition harbor_safety_wit_18 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) <> 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition harbor_safety_wit_19 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) = 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl)) )
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> (distinct + 1 ))
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((tail + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tail + 1 )) ”
.

Definition harbor_safety_wit_20 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) = 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl)) )
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> (distinct + 1 ))
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition harbor_safety_wit_21 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) <> 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl)) )
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((tail + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tail + 1 )) ”
.

Definition harbor_safety_wit_22 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) <> 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl)) )
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition harbor_safety_wit_23 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (tail >= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat < n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH15 : (tail <= limit)) (PreH16 : (limit <= total)) (PreH17 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH18 : (0 <= distinct)) (PreH19 : (distinct <= (tail - head ))) (PreH20 : (CountryWindow co fl head tail distinct )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH23 : (HarborAnswers st pt co al boat )),
  (IntArray.full ship_time n st )
  **  ((( &( "threshold" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (((Znth boat st 0) - 86400 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth boat st 0) - 86400 )) ”
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (tail >= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat < n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH15 : (tail <= limit)) (PreH16 : (limit <= total)) (PreH17 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH18 : (0 <= distinct)) (PreH19 : (distinct <= (tail - head ))) (PreH20 : (CountryWindow co fl head tail distinct )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH23 : (HarborAnswers st pt co al boat )),
  (IntArray.full ship_time n st )
  **  ((( &( "threshold" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (((Znth boat st 0) - 86400 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth boat st 0) - 86400 )) ”
).

Definition harbor_safety_wit_23_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (tail >= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat < n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH15 : (tail <= limit)) (PreH16 : (limit <= total)) (PreH17 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH18 : (0 <= distinct)) (PreH19 : (distinct <= (tail - head ))) (PreH20 : (CountryWindow co fl head tail distinct )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH23 : (HarborAnswers st pt co al boat )),
  (IntArray.full ship_time n st )
  **  ((( &( "threshold" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (((Znth boat st 0) - 86400 ) <= INT_MAX) ”
.

Definition harbor_safety_wit_23_split_goal_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (tail >= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat < n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH15 : (tail <= limit)) (PreH16 : (limit <= total)) (PreH17 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH18 : (0 <= distinct)) (PreH19 : (distinct <= (tail - head ))) (PreH20 : (CountryWindow co fl head tail distinct )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH23 : (HarborAnswers st pt co al boat )),
  (IntArray.full ship_time n st )
  **  ((( &( "threshold" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((INT_MIN) <= ((Znth boat st 0) - 86400 )) ”
.

Definition harbor_safety_wit_24 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (tail >= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat < n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH15 : (tail <= limit)) (PreH16 : (limit <= total)) (PreH17 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH18 : (0 <= distinct)) (PreH19 : (distinct <= (tail - head ))) (PreH20 : (CountryWindow co fl head tail distinct )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH23 : (HarborAnswers st pt co al boat )),
  (IntArray.full ship_time n st )
  **  ((( &( "threshold" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (86400 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 86400) ”
.

Definition harbor_safety_wit_25 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (head < tail)) (PreH2 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (tail <= total)) (PreH19 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH20 : (limit = tail)) (PreH21 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH22 : ((-86399) <= threshold)) (PreH23 : (threshold <= 999913600)) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH29 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (((Znth nation fl 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth nation fl 0) - 1 )) ”
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (head < tail)) (PreH2 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (tail <= total)) (PreH19 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH20 : (limit = tail)) (PreH21 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH22 : ((-86399) <= threshold)) (PreH23 : (threshold <= 999913600)) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH29 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (((Znth nation fl 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth nation fl 0) - 1 )) ”
).

Definition harbor_safety_wit_25_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (head < tail)) (PreH2 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (tail <= total)) (PreH19 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH20 : (limit = tail)) (PreH21 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH22 : ((-86399) <= threshold)) (PreH23 : (threshold <= 999913600)) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH29 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (((Znth nation fl 0) - 1 ) <= INT_MAX) ”
.

Definition harbor_safety_wit_25_split_goal_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (head < tail)) (PreH2 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (tail <= total)) (PreH19 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH20 : (limit = tail)) (PreH21 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH22 : ((-86399) <= threshold)) (PreH23 : (threshold <= 999913600)) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH29 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((INT_MIN) <= ((Znth nation fl 0) - 1 )) ”
.

Definition harbor_safety_wit_26 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (head < tail)) (PreH2 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (tail <= total)) (PreH19 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH20 : (limit = tail)) (PreH21 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH22 : ((-86399) <= threshold)) (PreH23 : (threshold <= 999913600)) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH29 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition harbor_safety_wit_27 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (head < tail)) (PreH2 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (tail <= total)) (PreH19 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH20 : (limit = tail)) (PreH21 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH22 : ((-86399) <= threshold)) (PreH23 : (threshold <= 999913600)) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH29 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) )
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition harbor_safety_wit_28 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) = 0)) (PreH2 : (head < tail)) (PreH3 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH4 : (1 <= nation)) (PreH5 : (nation <= 100000)) (PreH6 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (c = 100001)) (PreH12 : (Pre n total st se pt co )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH14 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH15 : (0 <= boat)) (PreH16 : (boat < n)) (PreH17 : (0 <= head)) (PreH18 : (head <= tail)) (PreH19 : (tail <= total)) (PreH20 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH21 : (limit = tail)) (PreH22 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH23 : ((-86399) <= threshold)) (PreH24 : (threshold <= 999913600)) (PreH25 : (0 <= distinct)) (PreH26 : (distinct <= (tail - head ))) (PreH27 : (CountryWindow co fl head tail distinct )) (PreH28 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH30 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) )
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((distinct - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (distinct - 1 )) ”
.

Definition harbor_safety_wit_29 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) = 0)) (PreH2 : (head < tail)) (PreH3 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH4 : (1 <= nation)) (PreH5 : (nation <= 100000)) (PreH6 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (c = 100001)) (PreH12 : (Pre n total st se pt co )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH14 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH15 : (0 <= boat)) (PreH16 : (boat < n)) (PreH17 : (0 <= head)) (PreH18 : (head <= tail)) (PreH19 : (tail <= total)) (PreH20 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH21 : (limit = tail)) (PreH22 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH23 : ((-86399) <= threshold)) (PreH24 : (threshold <= 999913600)) (PreH25 : (0 <= distinct)) (PreH26 : (distinct <= (tail - head ))) (PreH27 : (CountryWindow co fl head tail distinct )) (PreH28 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH30 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) )
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition harbor_safety_wit_30 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) = 0)) (PreH2 : (head < tail)) (PreH3 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH4 : (1 <= nation)) (PreH5 : (nation <= 100000)) (PreH6 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (c = 100001)) (PreH12 : (Pre n total st se pt co )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH14 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH15 : (0 <= boat)) (PreH16 : (boat < n)) (PreH17 : (0 <= head)) (PreH18 : (head <= tail)) (PreH19 : (tail <= total)) (PreH20 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH21 : (limit = tail)) (PreH22 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH23 : ((-86399) <= threshold)) (PreH24 : (threshold <= 999913600)) (PreH25 : (0 <= distinct)) (PreH26 : (distinct <= (tail - head ))) (PreH27 : (CountryWindow co fl head tail distinct )) (PreH28 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH30 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) )
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> (distinct - 1 ))
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((head + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (head + 1 )) ”
.

Definition harbor_safety_wit_31 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) = 0)) (PreH2 : (head < tail)) (PreH3 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH4 : (1 <= nation)) (PreH5 : (nation <= 100000)) (PreH6 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (c = 100001)) (PreH12 : (Pre n total st se pt co )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH14 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH15 : (0 <= boat)) (PreH16 : (boat < n)) (PreH17 : (0 <= head)) (PreH18 : (head <= tail)) (PreH19 : (tail <= total)) (PreH20 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH21 : (limit = tail)) (PreH22 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH23 : ((-86399) <= threshold)) (PreH24 : (threshold <= 999913600)) (PreH25 : (0 <= distinct)) (PreH26 : (distinct <= (tail - head ))) (PreH27 : (CountryWindow co fl head tail distinct )) (PreH28 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH30 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) )
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> (distinct - 1 ))
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition harbor_safety_wit_32 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) <> 0)) (PreH2 : (head < tail)) (PreH3 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH4 : (1 <= nation)) (PreH5 : (nation <= 100000)) (PreH6 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (c = 100001)) (PreH12 : (Pre n total st se pt co )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH14 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH15 : (0 <= boat)) (PreH16 : (boat < n)) (PreH17 : (0 <= head)) (PreH18 : (head <= tail)) (PreH19 : (tail <= total)) (PreH20 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH21 : (limit = tail)) (PreH22 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH23 : ((-86399) <= threshold)) (PreH24 : (threshold <= 999913600)) (PreH25 : (0 <= distinct)) (PreH26 : (distinct <= (tail - head ))) (PreH27 : (CountryWindow co fl head tail distinct )) (PreH28 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH30 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) )
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((head + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (head + 1 )) ”
.

Definition harbor_safety_wit_33 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) <> 0)) (PreH2 : (head < tail)) (PreH3 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH4 : (1 <= nation)) (PreH5 : (nation <= 100000)) (PreH6 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (c = 100001)) (PreH12 : (Pre n total st se pt co )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH14 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH15 : (0 <= boat)) (PreH16 : (boat < n)) (PreH17 : (0 <= head)) (PreH18 : (head <= tail)) (PreH19 : (tail <= total)) (PreH20 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH21 : (limit = tail)) (PreH22 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH23 : ((-86399) <= threshold)) (PreH24 : (threshold <= 999913600)) (PreH25 : (0 <= distinct)) (PreH26 : (distinct <= (tail - head ))) (PreH27 : (CountryWindow co fl head tail distinct )) (PreH28 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH30 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) )
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition harbor_safety_wit_34 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat < n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (tail <= total)) (PreH15 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH16 : (limit = tail)) (PreH17 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH18 : ((-86399) <= threshold)) (PreH19 : (threshold <= 999913600)) (PreH20 : (0 <= distinct)) (PreH21 : (distinct <= (tail - head ))) (PreH22 : (CountryWindow co fl head tail distinct )) (PreH23 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH25 : (HarborAnswers st pt co al boat )),
  (IntArray.seg answer 0 (boat + 1 ) ((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))) )
  **  (IntArray.undef_seg answer (boat + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
|--
  “ ((boat + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (boat + 1 )) ”
.

Definition harbor_safety_wit_35 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat < n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (tail <= total)) (PreH15 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH16 : (limit = tail)) (PreH17 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH18 : ((-86399) <= threshold)) (PreH19 : (threshold <= 999913600)) (PreH20 : (0 <= distinct)) (PreH21 : (distinct <= (tail - head ))) (PreH22 : (CountryWindow co fl head tail distinct )) (PreH23 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH25 : (HarborAnswers st pt co al boat )),
  (IntArray.seg answer 0 (boat + 1 ) ((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))) )
  **  (IntArray.undef_seg answer (boat + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition harbor_safety_wit_36 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : ((Znth head pt 0) > threshold)) (PreH2 : (head < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= total)) (PreH6 : (total <= 300000)) (PreH7 : (c = 100001)) (PreH8 : (Pre n total st se pt co )) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH10 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH11 : (0 <= boat)) (PreH12 : (boat < n)) (PreH13 : (0 <= head)) (PreH14 : (head <= tail)) (PreH15 : (tail <= total)) (PreH16 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH17 : (limit = tail)) (PreH18 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH19 : ((-86399) <= threshold)) (PreH20 : (threshold <= 999913600)) (PreH21 : (0 <= distinct)) (PreH22 : (distinct <= (tail - head ))) (PreH23 : (CountryWindow co fl head tail distinct )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH26 : (HarborAnswers st pt co al boat )),
  (IntArray.seg answer 0 (boat + 1 ) ((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))) )
  **  (IntArray.undef_seg answer (boat + 1 ) n )
  **  (IntArray.full passenger_time total pt )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
|--
  “ ((boat + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (boat + 1 )) ”
.

Definition harbor_safety_wit_37 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : ((Znth head pt 0) > threshold)) (PreH2 : (head < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= total)) (PreH6 : (total <= 300000)) (PreH7 : (c = 100001)) (PreH8 : (Pre n total st se pt co )) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH10 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH11 : (0 <= boat)) (PreH12 : (boat < n)) (PreH13 : (0 <= head)) (PreH14 : (head <= tail)) (PreH15 : (tail <= total)) (PreH16 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH17 : (limit = tail)) (PreH18 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH19 : ((-86399) <= threshold)) (PreH20 : (threshold <= 999913600)) (PreH21 : (0 <= distinct)) (PreH22 : (distinct <= (tail - head ))) (PreH23 : (CountryWindow co fl head tail distinct )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH26 : (HarborAnswers st pt co al boat )),
  (IntArray.seg answer 0 (boat + 1 ) ((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))) )
  **  (IntArray.undef_seg answer (boat + 1 ) n )
  **  (IntArray.full passenger_time total pt )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition harbor_entail_wit_1 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= total)) (PreH4 : (total <= 300000)) (PreH5 : (Pre n total st se pt co )) (PreH6 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH7 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((((1 <= ((@Znth Z) (p) (pt) (0))) /\ (((@Znth Z) (p) (pt) (0)) <= 1000000000)) /\ (1 <= ((@Znth Z) (p) (co) (0)))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH8 : forall (b : Z), (((0 <= b) /\ (b <= n)) -> ((0 <= ((@Znth Z) (b) (se) (0))) /\ (((@Znth Z) (b) (se) (0)) <= total)))),
  ((( &( "c" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.undef_full frequency 100001 )
  **  (IntArray.undef_full answer n )
|--
  EX (fl: (@list Z))  (c: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 100001) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg frequency 0 c fl )
  **  (IntArray.undef_seg frequency c 100001 )
  **  (IntArray.undef_full answer n )
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z)  (PreH1 : (((@Zlength Z) (co)) = total)) (PreH2 : (((@Zlength Z) (pt)) = total)) (PreH3 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (st)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= total)) (PreH8 : (total <= 300000)) (PreH9 : (Pre n total st se pt co )) (PreH10 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((((1 <= ((@Znth Z) (p) (pt) (0))) /\ (((@Znth Z) (p) (pt) (0)) <= 1000000000)) /\ (1 <= ((@Znth Z) (p) (co) (0)))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH12 : forall (b : Z), (((0 <= b) /\ (b <= n)) -> ((0 <= ((@Znth Z) (b) (se) (0))) /\ (((@Znth Z) (b) (se) (0)) <= total)))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < 0)) -> (((@Znth Z) (j) ((@nil Z)) (0)) = 0)) ”
  &&  emp
).

Definition harbor_entail_wit_1_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z)  (PreH1 : (((@Zlength Z) (co)) = total)) (PreH2 : (((@Zlength Z) (pt)) = total)) (PreH3 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (st)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= total)) (PreH8 : (total <= 300000)) (PreH9 : (Pre n total st se pt co )) (PreH10 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((((1 <= ((@Znth Z) (p) (pt) (0))) /\ (((@Znth Z) (p) (pt) (0)) <= 1000000000)) /\ (1 <= ((@Znth Z) (p) (co) (0)))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH12 : forall (b : Z), (((0 <= b) /\ (b <= n)) -> ((0 <= ((@Znth Z) (b) (se) (0))) /\ (((@Znth Z) (b) (se) (0)) <= total)))),
  forall (j : Z), (((0 <= j) /\ (j < 0)) -> (((@Znth Z) (j) ((@nil Z)) (0)) = 0))
.

Definition harbor_entail_wit_2 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (c <= 100000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (Pre n total st se pt co )) (PreH7 : (0 <= c)) (PreH8 : (c <= 100001)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  (IntArray.seg frequency 0 (c + 1 ) ((@app Z) (fl) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (c + 1 ) 100001 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> (c + 1 ))
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.undef_full answer n )
|--
  EX (fl_2: (@list Z))  (c_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ (0 <= c_2) ”
  &&  “ (c_2 <= 100001) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c_2)) -> (((@Znth Z) (j) (fl_2) (0)) = 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c_2)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg frequency 0 c_2 fl_2 )
  **  (IntArray.undef_seg frequency c_2 100001 )
  **  (IntArray.undef_full answer n )
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (fl) (((@cons Z) (0) ((@nil Z))))))) = ((c + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (c <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (Pre n total st se pt co )) (PreH12 : (0 <= c)) (PreH13 : (c <= 100001)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < (c + 1 ))) -> (((@Znth Z) (j) (((@app Z) (fl) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)) ”
  &&  emp
).

Definition harbor_entail_wit_2_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (fl) (((@cons Z) (0) ((@nil Z))))))) = ((c + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (c <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (Pre n total st se pt co )) (PreH12 : (0 <= c)) (PreH13 : (c <= 100001)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  forall (j : Z), (((0 <= j) /\ (j < (c + 1 ))) -> (((@Znth Z) (j) (((@app Z) (fl) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0))
.

Definition harbor_entail_wit_3 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (c > 100000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (Pre n total st se pt co )) (PreH7 : (0 <= c)) (PreH8 : (c <= 100001)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  ((( &( "distinct" ) )) # Int  |-> 0)
  **  ((( &( "tail" ) )) # Int  |-> 0)
  **  ((( &( "head" ) )) # Int  |-> 0)
  **  ((( &( "boat" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg frequency 0 c fl )
  **  (IntArray.undef_seg frequency c 100001 )
  **  (IntArray.undef_full answer n )
|--
  EX (fl_2: (@list Z))  (al: (@list Z))  (c_2: Z)  (boat: Z)  (head: Z)  (tail: Z)  (distinct: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c_2 = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat <= n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= total) ”
  &&  “ (tail = ((@Znth Z) (boat) (se) (0))) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl_2 head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl_2) (0))) /\ (((@Znth Z) (j) (fl_2) (0)) <= (tail - head )))) ”
  &&  “ ((boat = 0) -> (head = 0)) ”
  &&  “ ((0 < boat) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) ((boat - 1 )) (st) (0)) - 86400 )))) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c_2)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl_2 )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (((@Zlength Z) (fl)) = (c - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (c > 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (Pre n total st se pt co )) (PreH12 : (0 <= c)) (PreH13 : (c <= 100001)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  TT && emp 
|--
  “ (HarborAnswers st pt co (@nil Z) 0 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (((@Znth Z) (0) (se) (0)) - 0 )))) ”
  &&  “ (CountryWindow co fl 0 ((@Znth Z) (0) (se) (0)) 0 ) ”
  &&  “ (0 <= (((@Znth Z) (0) (se) (0)) - 0 )) ”
  &&  “ (((@Znth Z) (0) (se) (0)) <= total) ”
  &&  “ (0 <= ((@Znth Z) (0) (se) (0))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ (0 = ((@Znth Z) (0) (se) (0))) ”
  &&  “ (0 = ((@Znth Z) (0) (se) (0))) ”
  &&  “ (0 = ((@Znth Z) (0) (se) (0))) ”
  &&  emp
).

Definition harbor_entail_wit_3_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (((@Zlength Z) (fl)) = (c - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (c > 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (Pre n total st se pt co )) (PreH12 : (0 <= c)) (PreH13 : (c <= 100001)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  (HarborAnswers st pt co (@nil Z) 0 )
.

Definition harbor_entail_wit_3_split_goal_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (((@Zlength Z) (fl)) = (c - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (c > 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (Pre n total st se pt co )) (PreH12 : (0 <= c)) (PreH13 : (c <= 100001)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (((@Znth Z) (0) (se) (0)) - 0 ))))
.

Definition harbor_entail_wit_3_split_goal_3 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (((@Zlength Z) (fl)) = (c - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (c > 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (Pre n total st se pt co )) (PreH12 : (0 <= c)) (PreH13 : (c <= 100001)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  (CountryWindow co fl 0 ((@Znth Z) (0) (se) (0)) 0 )
.

Definition harbor_entail_wit_3_split_goal_4 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (((@Zlength Z) (fl)) = (c - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (c > 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (Pre n total st se pt co )) (PreH12 : (0 <= c)) (PreH13 : (c <= 100001)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  (0 <= (((@Znth Z) (0) (se) (0)) - 0 ))
.

Definition harbor_entail_wit_3_split_goal_5 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (((@Zlength Z) (fl)) = (c - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (c > 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (Pre n total st se pt co )) (PreH12 : (0 <= c)) (PreH13 : (c <= 100001)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  (((@Znth Z) (0) (se) (0)) <= total)
.

Definition harbor_entail_wit_3_split_goal_6 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (((@Zlength Z) (fl)) = (c - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (c > 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (Pre n total st se pt co )) (PreH12 : (0 <= c)) (PreH13 : (c <= 100001)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  (0 <= ((@Znth Z) (0) (se) (0)))
.

Definition harbor_entail_wit_3_split_goal_7 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (((@Zlength Z) (fl)) = (c - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (c > 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (Pre n total st se pt co )) (PreH12 : (0 <= c)) (PreH13 : (c <= 100001)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))
.

Definition harbor_entail_wit_3_split_goal_8 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (((@Zlength Z) (fl)) = (c - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (c > 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (Pre n total st se pt co )) (PreH12 : (0 <= c)) (PreH13 : (c <= 100001)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))
.

Definition harbor_entail_wit_3_split_goal_9 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (((@Zlength Z) (fl)) = (c - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (c > 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (Pre n total st se pt co )) (PreH12 : (0 <= c)) (PreH13 : (c <= 100001)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  (0 = ((@Znth Z) (0) (se) (0)))
.

Definition harbor_entail_wit_3_split_goal_10 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (((@Zlength Z) (fl)) = (c - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (c > 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (Pre n total st se pt co )) (PreH12 : (0 <= c)) (PreH13 : (c <= 100001)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  (0 = ((@Znth Z) (0) (se) (0)))
.

Definition harbor_entail_wit_3_split_goal_11 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (((@Zlength Z) (fl)) = (c - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (c > 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (Pre n total st se pt co )) (PreH12 : (0 <= c)) (PreH13 : (c <= 100001)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  (0 = ((@Znth Z) (0) (se) (0)))
.

Definition harbor_entail_wit_4 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (distinct: Z)  (PreH1 : (boat < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat <= n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (tail <= total)) (PreH15 : (tail = ((@Znth Z) (boat) (se) (0)))) (PreH16 : (0 <= distinct)) (PreH17 : (distinct <= (tail - head ))) (PreH18 : (CountryWindow co fl head tail distinct )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH20 : ((boat = 0) -> (head = 0))) (PreH21 : ((0 < boat) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) ((boat - 1 )) (st) (0)) - 86400 ))))) (PreH22 : (HarborAnswers st pt co al boat )),
  (IntArray.full ship_end (n + 1 ) se )
  **  ((( &( "limit" ) )) # Int  |-> (Znth (boat + 1 ) se 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  EX (fl_2: (@list Z))  (al_2: (@list Z))  (c_2: Z)  (boat_2: Z)  (head_2: Z)  (tail_2: Z)  (limit: Z)  (distinct_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c_2 = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat_2) ”
  &&  “ (boat_2 < n) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (((@Znth Z) (boat_2) (se) (0)) <= tail_2) ”
  &&  “ (tail_2 <= limit) ”
  &&  “ (limit <= total) ”
  &&  “ (limit = ((@Znth Z) ((boat_2 + 1 )) (se) (0))) ”
  &&  “ (0 <= distinct_2) ”
  &&  “ (distinct_2 <= (tail_2 - head_2 )) ”
  &&  “ (CountryWindow co fl_2 head_2 tail_2 distinct_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl_2) (0))) /\ (((@Znth Z) (j) (fl_2) (0)) <= (tail_2 - head_2 )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head_2)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat_2) (st) (0)) - 86400 ))) ”
  &&  “ (HarborAnswers st pt co al_2 boat_2 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c_2)
  **  ((( &( "boat" ) )) # Int  |-> boat_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct_2)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl_2 )
  **  (IntArray.seg answer 0 boat_2 al_2 )
  **  (IntArray.undef_seg answer boat_2 n )
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (co)) = total)) (PreH4 : (((@Zlength Z) (pt)) = total)) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH7 : (boat < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= total)) (PreH11 : (total <= 300000)) (PreH12 : (c = 100001)) (PreH13 : (Pre n total st se pt co )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH16 : (0 <= boat)) (PreH17 : (boat <= n)) (PreH18 : (0 <= head)) (PreH19 : (head <= tail)) (PreH20 : (tail <= total)) (PreH21 : (tail = ((@Znth Z) (boat) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : ((boat = 0) -> (head = 0))) (PreH27 : ((0 < boat) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) ((boat - 1 )) (st) (0)) - 86400 ))))) (PreH28 : (HarborAnswers st pt co al boat )),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 ))) ”
  &&  “ (((@Znth Z) ((boat + 1 )) (se) (0)) <= total) ”
  &&  “ (tail <= ((@Znth Z) ((boat + 1 )) (se) (0))) ”
  &&  emp
).

Definition harbor_entail_wit_4_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (co)) = total)) (PreH4 : (((@Zlength Z) (pt)) = total)) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH7 : (boat < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= total)) (PreH11 : (total <= 300000)) (PreH12 : (c = 100001)) (PreH13 : (Pre n total st se pt co )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH16 : (0 <= boat)) (PreH17 : (boat <= n)) (PreH18 : (0 <= head)) (PreH19 : (head <= tail)) (PreH20 : (tail <= total)) (PreH21 : (tail = ((@Znth Z) (boat) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : ((boat = 0) -> (head = 0))) (PreH27 : ((0 < boat) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) ((boat - 1 )) (st) (0)) - 86400 ))))) (PreH28 : (HarborAnswers st pt co al boat )),
  forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))
.

Definition harbor_entail_wit_4_split_goal_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (co)) = total)) (PreH4 : (((@Zlength Z) (pt)) = total)) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH7 : (boat < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= total)) (PreH11 : (total <= 300000)) (PreH12 : (c = 100001)) (PreH13 : (Pre n total st se pt co )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH16 : (0 <= boat)) (PreH17 : (boat <= n)) (PreH18 : (0 <= head)) (PreH19 : (head <= tail)) (PreH20 : (tail <= total)) (PreH21 : (tail = ((@Znth Z) (boat) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : ((boat = 0) -> (head = 0))) (PreH27 : ((0 < boat) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) ((boat - 1 )) (st) (0)) - 86400 ))))) (PreH28 : (HarborAnswers st pt co al boat )),
  (((@Znth Z) ((boat + 1 )) (se) (0)) <= total)
.

Definition harbor_entail_wit_4_split_goal_3 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (co)) = total)) (PreH4 : (((@Zlength Z) (pt)) = total)) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH7 : (boat < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= total)) (PreH11 : (total <= 300000)) (PreH12 : (c = 100001)) (PreH13 : (Pre n total st se pt co )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH16 : (0 <= boat)) (PreH17 : (boat <= n)) (PreH18 : (0 <= head)) (PreH19 : (head <= tail)) (PreH20 : (tail <= total)) (PreH21 : (tail = ((@Znth Z) (boat) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : ((boat = 0) -> (head = 0))) (PreH27 : ((0 < boat) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) ((boat - 1 )) (st) (0)) - 86400 ))))) (PreH28 : (HarborAnswers st pt co al boat )),
  (tail <= ((@Znth Z) ((boat + 1 )) (se) (0)))
.

Definition harbor_entail_wit_5 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (tail < limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat < n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH15 : (tail <= limit)) (PreH16 : (limit <= total)) (PreH17 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH18 : (0 <= distinct)) (PreH19 : (distinct <= (tail - head ))) (PreH20 : (CountryWindow co fl head tail distinct )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH23 : (HarborAnswers st pt co al boat )),
  (IntArray.full country total co )
  **  ((( &( "nation" ) )) # Int  |-> (Znth tail co 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  EX (fl_2: (@list Z))  (al_2: (@list Z))  (tail_2: Z)  (limit_2: Z)  (nation: Z)  (c_2: Z)  (boat_2: Z)  (head_2: Z)  (distinct_2: Z) ,
  “ (tail_2 < limit_2) ”
  &&  “ (1 <= nation) ”
  &&  “ (nation <= 100000) ”
  &&  “ (nation = ((@Znth Z) (tail_2) (co) (0))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c_2 = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat_2) ”
  &&  “ (boat_2 < n) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (((@Znth Z) (boat_2) (se) (0)) <= tail_2) ”
  &&  “ (tail_2 <= limit_2) ”
  &&  “ (limit_2 <= total) ”
  &&  “ (limit_2 = ((@Znth Z) ((boat_2 + 1 )) (se) (0))) ”
  &&  “ (0 <= distinct_2) ”
  &&  “ (distinct_2 <= (tail_2 - head_2 )) ”
  &&  “ (CountryWindow co fl_2 head_2 tail_2 distinct_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl_2) (0))) /\ (((@Znth Z) (j) (fl_2) (0)) <= (tail_2 - head_2 )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head_2)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat_2) (st) (0)) - 86400 ))) ”
  &&  “ (HarborAnswers st pt co al_2 boat_2 ) ”
  &&  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "limit" ) )) # Int  |-> limit_2)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c_2)
  **  ((( &( "boat" ) )) # Int  |-> boat_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "distinct" ) )) # Int  |-> distinct_2)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl_2 )
  **  (IntArray.seg answer 0 boat_2 al_2 )
  **  (IntArray.undef_seg answer boat_2 n )
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (co)) = total)) (PreH7 : (tail < limit)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= total)) (PreH11 : (total <= 300000)) (PreH12 : (c = 100001)) (PreH13 : (Pre n total st se pt co )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH16 : (0 <= boat)) (PreH17 : (boat < n)) (PreH18 : (0 <= head)) (PreH19 : (head <= tail)) (PreH20 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH21 : (tail <= limit)) (PreH22 : (limit <= total)) (PreH23 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH29 : (HarborAnswers st pt co al boat )),
  TT && emp 
|--
  “ (((@Znth Z) (tail) (co) (0)) <= 100000) ”
  &&  “ (1 <= ((@Znth Z) (tail) (co) (0))) ”
  &&  emp
).

Definition harbor_entail_wit_5_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (co)) = total)) (PreH7 : (tail < limit)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= total)) (PreH11 : (total <= 300000)) (PreH12 : (c = 100001)) (PreH13 : (Pre n total st se pt co )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH16 : (0 <= boat)) (PreH17 : (boat < n)) (PreH18 : (0 <= head)) (PreH19 : (head <= tail)) (PreH20 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH21 : (tail <= limit)) (PreH22 : (limit <= total)) (PreH23 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH29 : (HarborAnswers st pt co al boat )),
  (((@Znth Z) (tail) (co) (0)) <= 100000)
.

Definition harbor_entail_wit_5_split_goal_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (co)) = total)) (PreH7 : (tail < limit)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= total)) (PreH11 : (total <= 300000)) (PreH12 : (c = 100001)) (PreH13 : (Pre n total st se pt co )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH16 : (0 <= boat)) (PreH17 : (boat < n)) (PreH18 : (0 <= head)) (PreH19 : (head <= tail)) (PreH20 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH21 : (tail <= limit)) (PreH22 : (limit <= total)) (PreH23 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH29 : (HarborAnswers st pt co al boat )),
  (1 <= ((@Znth Z) (tail) (co) (0)))
.

Definition harbor_entail_wit_6_1 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) = 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl)) )
  **  ((( &( "tail" ) )) # Int  |-> (tail + 1 ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> (distinct + 1 ))
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  EX (fl_2: (@list Z))  (al_2: (@list Z))  (c_2: Z)  (boat_2: Z)  (head_2: Z)  (tail_2: Z)  (limit_2: Z)  (distinct_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c_2 = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat_2) ”
  &&  “ (boat_2 < n) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (((@Znth Z) (boat_2) (se) (0)) <= tail_2) ”
  &&  “ (tail_2 <= limit_2) ”
  &&  “ (limit_2 <= total) ”
  &&  “ (limit_2 = ((@Znth Z) ((boat_2 + 1 )) (se) (0))) ”
  &&  “ (0 <= distinct_2) ”
  &&  “ (distinct_2 <= (tail_2 - head_2 )) ”
  &&  “ (CountryWindow co fl_2 head_2 tail_2 distinct_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl_2) (0))) /\ (((@Znth Z) (j) (fl_2) (0)) <= (tail_2 - head_2 )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head_2)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat_2) (st) (0)) - 86400 ))) ”
  &&  “ (HarborAnswers st pt co al_2 boat_2 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c_2)
  **  ((( &( "boat" ) )) # Int  |-> boat_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "limit" ) )) # Int  |-> limit_2)
  **  ((( &( "distinct" ) )) # Int  |-> distinct_2)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl_2 )
  **  (IntArray.seg answer 0 boat_2 al_2 )
  **  (IntArray.undef_seg answer boat_2 n )
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl)))) = 100001)) (PreH7 : ((Znth nation fl 0) = 0)) (PreH8 : (tail < limit)) (PreH9 : (1 <= nation)) (PreH10 : (nation <= 100000)) (PreH11 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (0 <= total)) (PreH15 : (total <= 300000)) (PreH16 : (c = 100001)) (PreH17 : (Pre n total st se pt co )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH19 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH20 : (0 <= boat)) (PreH21 : (boat < n)) (PreH22 : (0 <= head)) (PreH23 : (head <= tail)) (PreH24 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH25 : (tail <= limit)) (PreH26 : (limit <= total)) (PreH27 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH28 : (0 <= distinct)) (PreH29 : (distinct <= (tail - head ))) (PreH30 : (CountryWindow co fl head tail distinct )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH33 : (HarborAnswers st pt co al boat )),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl))) (0))) /\ (((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl))) (0)) <= ((tail + 1 ) - head )))) ”
  &&  “ (CountryWindow co ((@replace_Znth Z) (nation) ((0 + 1 )) (fl)) head (tail + 1 ) (distinct + 1 ) ) ”
  &&  emp
).

Definition harbor_entail_wit_6_1_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl)))) = 100001)) (PreH7 : ((Znth nation fl 0) = 0)) (PreH8 : (tail < limit)) (PreH9 : (1 <= nation)) (PreH10 : (nation <= 100000)) (PreH11 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (0 <= total)) (PreH15 : (total <= 300000)) (PreH16 : (c = 100001)) (PreH17 : (Pre n total st se pt co )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH19 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH20 : (0 <= boat)) (PreH21 : (boat < n)) (PreH22 : (0 <= head)) (PreH23 : (head <= tail)) (PreH24 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH25 : (tail <= limit)) (PreH26 : (limit <= total)) (PreH27 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH28 : (0 <= distinct)) (PreH29 : (distinct <= (tail - head ))) (PreH30 : (CountryWindow co fl head tail distinct )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH33 : (HarborAnswers st pt co al boat )),
  forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl))) (0))) /\ (((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl))) (0)) <= ((tail + 1 ) - head ))))
.

Definition harbor_entail_wit_6_1_split_goal_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl)))) = 100001)) (PreH7 : ((Znth nation fl 0) = 0)) (PreH8 : (tail < limit)) (PreH9 : (1 <= nation)) (PreH10 : (nation <= 100000)) (PreH11 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (0 <= total)) (PreH15 : (total <= 300000)) (PreH16 : (c = 100001)) (PreH17 : (Pre n total st se pt co )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH19 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH20 : (0 <= boat)) (PreH21 : (boat < n)) (PreH22 : (0 <= head)) (PreH23 : (head <= tail)) (PreH24 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH25 : (tail <= limit)) (PreH26 : (limit <= total)) (PreH27 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH28 : (0 <= distinct)) (PreH29 : (distinct <= (tail - head ))) (PreH30 : (CountryWindow co fl head tail distinct )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH33 : (HarborAnswers st pt co al boat )),
  (CountryWindow co ((@replace_Znth Z) (nation) ((0 + 1 )) (fl)) head (tail + 1 ) (distinct + 1 ) )
.

Definition harbor_entail_wit_6_2 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) <> 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl)) )
  **  ((( &( "tail" ) )) # Int  |-> (tail + 1 ))
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  EX (fl_2: (@list Z))  (al_2: (@list Z))  (c_2: Z)  (boat_2: Z)  (head_2: Z)  (tail_2: Z)  (limit_2: Z)  (distinct_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c_2 = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat_2) ”
  &&  “ (boat_2 < n) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (((@Znth Z) (boat_2) (se) (0)) <= tail_2) ”
  &&  “ (tail_2 <= limit_2) ”
  &&  “ (limit_2 <= total) ”
  &&  “ (limit_2 = ((@Znth Z) ((boat_2 + 1 )) (se) (0))) ”
  &&  “ (0 <= distinct_2) ”
  &&  “ (distinct_2 <= (tail_2 - head_2 )) ”
  &&  “ (CountryWindow co fl_2 head_2 tail_2 distinct_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl_2) (0))) /\ (((@Znth Z) (j) (fl_2) (0)) <= (tail_2 - head_2 )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head_2)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat_2) (st) (0)) - 86400 ))) ”
  &&  “ (HarborAnswers st pt co al_2 boat_2 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c_2)
  **  ((( &( "boat" ) )) # Int  |-> boat_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "limit" ) )) # Int  |-> limit_2)
  **  ((( &( "distinct" ) )) # Int  |-> distinct_2)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl_2 )
  **  (IntArray.seg answer 0 boat_2 al_2 )
  **  (IntArray.undef_seg answer boat_2 n )
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl)))) = 100001)) (PreH7 : ((Znth nation fl 0) <> 0)) (PreH8 : (tail < limit)) (PreH9 : (1 <= nation)) (PreH10 : (nation <= 100000)) (PreH11 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (0 <= total)) (PreH15 : (total <= 300000)) (PreH16 : (c = 100001)) (PreH17 : (Pre n total st se pt co )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH19 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH20 : (0 <= boat)) (PreH21 : (boat < n)) (PreH22 : (0 <= head)) (PreH23 : (head <= tail)) (PreH24 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH25 : (tail <= limit)) (PreH26 : (limit <= total)) (PreH27 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH28 : (0 <= distinct)) (PreH29 : (distinct <= (tail - head ))) (PreH30 : (CountryWindow co fl head tail distinct )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH33 : (HarborAnswers st pt co al boat )),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl))) (0))) /\ (((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl))) (0)) <= ((tail + 1 ) - head )))) ”
  &&  “ (CountryWindow co ((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl)) head (tail + 1 ) distinct ) ”
  &&  emp
).

Definition harbor_entail_wit_6_2_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl)))) = 100001)) (PreH7 : ((Znth nation fl 0) <> 0)) (PreH8 : (tail < limit)) (PreH9 : (1 <= nation)) (PreH10 : (nation <= 100000)) (PreH11 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (0 <= total)) (PreH15 : (total <= 300000)) (PreH16 : (c = 100001)) (PreH17 : (Pre n total st se pt co )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH19 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH20 : (0 <= boat)) (PreH21 : (boat < n)) (PreH22 : (0 <= head)) (PreH23 : (head <= tail)) (PreH24 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH25 : (tail <= limit)) (PreH26 : (limit <= total)) (PreH27 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH28 : (0 <= distinct)) (PreH29 : (distinct <= (tail - head ))) (PreH30 : (CountryWindow co fl head tail distinct )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH33 : (HarborAnswers st pt co al boat )),
  forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl))) (0))) /\ (((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl))) (0)) <= ((tail + 1 ) - head ))))
.

Definition harbor_entail_wit_6_2_split_goal_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl)))) = 100001)) (PreH7 : ((Znth nation fl 0) <> 0)) (PreH8 : (tail < limit)) (PreH9 : (1 <= nation)) (PreH10 : (nation <= 100000)) (PreH11 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (0 <= total)) (PreH15 : (total <= 300000)) (PreH16 : (c = 100001)) (PreH17 : (Pre n total st se pt co )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH19 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH20 : (0 <= boat)) (PreH21 : (boat < n)) (PreH22 : (0 <= head)) (PreH23 : (head <= tail)) (PreH24 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH25 : (tail <= limit)) (PreH26 : (limit <= total)) (PreH27 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH28 : (0 <= distinct)) (PreH29 : (distinct <= (tail - head ))) (PreH30 : (CountryWindow co fl head tail distinct )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH33 : (HarborAnswers st pt co al boat )),
  (CountryWindow co ((@replace_Znth Z) (nation) (((Znth nation fl 0) + 1 )) (fl)) head (tail + 1 ) distinct )
.

Definition harbor_entail_wit_7 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (tail >= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat < n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH15 : (tail <= limit)) (PreH16 : (limit <= total)) (PreH17 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH18 : (0 <= distinct)) (PreH19 : (distinct <= (tail - head ))) (PreH20 : (CountryWindow co fl head tail distinct )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH23 : (HarborAnswers st pt co al boat )),
  (IntArray.full ship_time n st )
  **  ((( &( "threshold" ) )) # Int  |-> ((Znth boat st 0) - 86400 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  EX (fl_2: (@list Z))  (al_2: (@list Z))  (c_2: Z)  (boat_2: Z)  (head_2: Z)  (tail_2: Z)  (limit_2: Z)  (threshold: Z)  (distinct_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c_2 = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat_2) ”
  &&  “ (boat_2 < n) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (tail_2 <= total) ”
  &&  “ (tail_2 = ((@Znth Z) ((boat_2 + 1 )) (se) (0))) ”
  &&  “ (limit_2 = tail_2) ”
  &&  “ (threshold = (((@Znth Z) (boat_2) (st) (0)) - 86400 )) ”
  &&  “ ((-86399) <= threshold) ”
  &&  “ (threshold <= 999913600) ”
  &&  “ (0 <= distinct_2) ”
  &&  “ (distinct_2 <= (tail_2 - head_2 )) ”
  &&  “ (CountryWindow co fl_2 head_2 tail_2 distinct_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl_2) (0))) /\ (((@Znth Z) (j) (fl_2) (0)) <= (tail_2 - head_2 )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head_2)) -> (((@Znth Z) (p) (pt) (0)) <= threshold)) ”
  &&  “ (HarborAnswers st pt co al_2 boat_2 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c_2)
  **  ((( &( "boat" ) )) # Int  |-> boat_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "limit" ) )) # Int  |-> limit_2)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "distinct" ) )) # Int  |-> distinct_2)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl_2 )
  **  (IntArray.seg answer 0 boat_2 al_2 )
  **  (IntArray.undef_seg answer boat_2 n )
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (co)) = total)) (PreH4 : (((@Zlength Z) (pt)) = total)) (PreH5 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (st)) = n)) (PreH7 : (tail >= limit)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= total)) (PreH11 : (total <= 300000)) (PreH12 : (c = 100001)) (PreH13 : (Pre n total st se pt co )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH16 : (0 <= boat)) (PreH17 : (boat < n)) (PreH18 : (0 <= head)) (PreH19 : (head <= tail)) (PreH20 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH21 : (tail <= limit)) (PreH22 : (limit <= total)) (PreH23 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH29 : (HarborAnswers st pt co al boat )),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (((@Znth Z) ((boat + 1 )) (se) (0)) - head )))) ”
  &&  “ (CountryWindow co fl head limit distinct ) ”
  &&  “ ((((@Znth Z) (boat) (st) (0)) - 86400 ) <= 999913600) ”
  &&  “ ((-86399) <= (((@Znth Z) (boat) (st) (0)) - 86400 )) ”
  &&  emp
).

Definition harbor_entail_wit_7_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (co)) = total)) (PreH4 : (((@Zlength Z) (pt)) = total)) (PreH5 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (st)) = n)) (PreH7 : (tail >= limit)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= total)) (PreH11 : (total <= 300000)) (PreH12 : (c = 100001)) (PreH13 : (Pre n total st se pt co )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH16 : (0 <= boat)) (PreH17 : (boat < n)) (PreH18 : (0 <= head)) (PreH19 : (head <= tail)) (PreH20 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH21 : (tail <= limit)) (PreH22 : (limit <= total)) (PreH23 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH29 : (HarborAnswers st pt co al boat )),
  forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (((@Znth Z) ((boat + 1 )) (se) (0)) - head ))))
.

Definition harbor_entail_wit_7_split_goal_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (co)) = total)) (PreH4 : (((@Zlength Z) (pt)) = total)) (PreH5 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (st)) = n)) (PreH7 : (tail >= limit)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= total)) (PreH11 : (total <= 300000)) (PreH12 : (c = 100001)) (PreH13 : (Pre n total st se pt co )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH16 : (0 <= boat)) (PreH17 : (boat < n)) (PreH18 : (0 <= head)) (PreH19 : (head <= tail)) (PreH20 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH21 : (tail <= limit)) (PreH22 : (limit <= total)) (PreH23 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH29 : (HarborAnswers st pt co al boat )),
  (CountryWindow co fl head limit distinct )
.

Definition harbor_entail_wit_7_split_goal_3 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (co)) = total)) (PreH4 : (((@Zlength Z) (pt)) = total)) (PreH5 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (st)) = n)) (PreH7 : (tail >= limit)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= total)) (PreH11 : (total <= 300000)) (PreH12 : (c = 100001)) (PreH13 : (Pre n total st se pt co )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH16 : (0 <= boat)) (PreH17 : (boat < n)) (PreH18 : (0 <= head)) (PreH19 : (head <= tail)) (PreH20 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH21 : (tail <= limit)) (PreH22 : (limit <= total)) (PreH23 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH29 : (HarborAnswers st pt co al boat )),
  ((((@Znth Z) (boat) (st) (0)) - 86400 ) <= 999913600)
.

Definition harbor_entail_wit_7_split_goal_4 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (co)) = total)) (PreH4 : (((@Zlength Z) (pt)) = total)) (PreH5 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (st)) = n)) (PreH7 : (tail >= limit)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= total)) (PreH11 : (total <= 300000)) (PreH12 : (c = 100001)) (PreH13 : (Pre n total st se pt co )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH16 : (0 <= boat)) (PreH17 : (boat < n)) (PreH18 : (0 <= head)) (PreH19 : (head <= tail)) (PreH20 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH21 : (tail <= limit)) (PreH22 : (limit <= total)) (PreH23 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH29 : (HarborAnswers st pt co al boat )),
  ((-86399) <= (((@Znth Z) (boat) (st) (0)) - 86400 ))
.

Definition harbor_entail_wit_8 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : ((Znth head pt 0) <= threshold)) (PreH2 : (head < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= total)) (PreH6 : (total <= 300000)) (PreH7 : (c = 100001)) (PreH8 : (Pre n total st se pt co )) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH10 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH11 : (0 <= boat)) (PreH12 : (boat < n)) (PreH13 : (0 <= head)) (PreH14 : (head <= tail)) (PreH15 : (tail <= total)) (PreH16 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH17 : (limit = tail)) (PreH18 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH19 : ((-86399) <= threshold)) (PreH20 : (threshold <= 999913600)) (PreH21 : (0 <= distinct)) (PreH22 : (distinct <= (tail - head ))) (PreH23 : (CountryWindow co fl head tail distinct )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH26 : (HarborAnswers st pt co al boat )),
  (IntArray.full country total co )
  **  ((( &( "nation" ) )) # Int  |-> (Znth head co 0))
  **  (IntArray.full passenger_time total pt )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  EX (fl_2: (@list Z))  (al_2: (@list Z))  (head_2: Z)  (tail_2: Z)  (threshold_2: Z)  (nation: Z)  (c_2: Z)  (boat_2: Z)  (limit_2: Z)  (distinct_2: Z) ,
  “ (head_2 < tail_2) ”
  &&  “ (((@Znth Z) (head_2) (pt) (0)) <= threshold_2) ”
  &&  “ (1 <= nation) ”
  &&  “ (nation <= 100000) ”
  &&  “ (nation = ((@Znth Z) (head_2) (co) (0))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c_2 = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat_2) ”
  &&  “ (boat_2 < n) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (tail_2 <= total) ”
  &&  “ (tail_2 = ((@Znth Z) ((boat_2 + 1 )) (se) (0))) ”
  &&  “ (limit_2 = tail_2) ”
  &&  “ (threshold_2 = (((@Znth Z) (boat_2) (st) (0)) - 86400 )) ”
  &&  “ ((-86399) <= threshold_2) ”
  &&  “ (threshold_2 <= 999913600) ”
  &&  “ (0 <= distinct_2) ”
  &&  “ (distinct_2 <= (tail_2 - head_2 )) ”
  &&  “ (CountryWindow co fl_2 head_2 tail_2 distinct_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl_2) (0))) /\ (((@Znth Z) (j) (fl_2) (0)) <= (tail_2 - head_2 )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head_2)) -> (((@Znth Z) (p) (pt) (0)) <= threshold_2)) ”
  &&  “ (HarborAnswers st pt co al_2 boat_2 ) ”
  &&  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "threshold" ) )) # Int  |-> threshold_2)
  **  ((( &( "nation" ) )) # Int  |-> nation)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c_2)
  **  ((( &( "boat" ) )) # Int  |-> boat_2)
  **  ((( &( "limit" ) )) # Int  |-> limit_2)
  **  ((( &( "distinct" ) )) # Int  |-> distinct_2)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl_2 )
  **  (IntArray.seg answer 0 boat_2 al_2 )
  **  (IntArray.undef_seg answer boat_2 n )
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (st)) = n)) (PreH5 : (((@Zlength Z) (pt)) = total)) (PreH6 : (((@Zlength Z) (co)) = total)) (PreH7 : ((Znth head pt 0) <= threshold)) (PreH8 : (head < tail)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (0 <= total)) (PreH12 : (total <= 300000)) (PreH13 : (c = 100001)) (PreH14 : (Pre n total st se pt co )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH16 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH17 : (0 <= boat)) (PreH18 : (boat < n)) (PreH19 : (0 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= total)) (PreH22 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH23 : (limit = tail)) (PreH24 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH25 : ((-86399) <= threshold)) (PreH26 : (threshold <= 999913600)) (PreH27 : (0 <= distinct)) (PreH28 : (distinct <= (tail - head ))) (PreH29 : (CountryWindow co fl head tail distinct )) (PreH30 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH32 : (HarborAnswers st pt co al boat )),
  TT && emp 
|--
  “ (((@Znth Z) (head) (co) (0)) <= 100000) ”
  &&  “ (1 <= ((@Znth Z) (head) (co) (0))) ”
  &&  emp
).

Definition harbor_entail_wit_8_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (st)) = n)) (PreH5 : (((@Zlength Z) (pt)) = total)) (PreH6 : (((@Zlength Z) (co)) = total)) (PreH7 : ((Znth head pt 0) <= threshold)) (PreH8 : (head < tail)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (0 <= total)) (PreH12 : (total <= 300000)) (PreH13 : (c = 100001)) (PreH14 : (Pre n total st se pt co )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH16 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH17 : (0 <= boat)) (PreH18 : (boat < n)) (PreH19 : (0 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= total)) (PreH22 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH23 : (limit = tail)) (PreH24 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH25 : ((-86399) <= threshold)) (PreH26 : (threshold <= 999913600)) (PreH27 : (0 <= distinct)) (PreH28 : (distinct <= (tail - head ))) (PreH29 : (CountryWindow co fl head tail distinct )) (PreH30 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH32 : (HarborAnswers st pt co al boat )),
  (((@Znth Z) (head) (co) (0)) <= 100000)
.

Definition harbor_entail_wit_8_split_goal_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (st)) = n)) (PreH5 : (((@Zlength Z) (pt)) = total)) (PreH6 : (((@Zlength Z) (co)) = total)) (PreH7 : ((Znth head pt 0) <= threshold)) (PreH8 : (head < tail)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (0 <= total)) (PreH12 : (total <= 300000)) (PreH13 : (c = 100001)) (PreH14 : (Pre n total st se pt co )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH16 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH17 : (0 <= boat)) (PreH18 : (boat < n)) (PreH19 : (0 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= total)) (PreH22 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH23 : (limit = tail)) (PreH24 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH25 : ((-86399) <= threshold)) (PreH26 : (threshold <= 999913600)) (PreH27 : (0 <= distinct)) (PreH28 : (distinct <= (tail - head ))) (PreH29 : (CountryWindow co fl head tail distinct )) (PreH30 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH32 : (HarborAnswers st pt co al boat )),
  (1 <= ((@Znth Z) (head) (co) (0)))
.

Definition harbor_entail_wit_9_1 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) = 0)) (PreH2 : (head < tail)) (PreH3 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH4 : (1 <= nation)) (PreH5 : (nation <= 100000)) (PreH6 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (c = 100001)) (PreH12 : (Pre n total st se pt co )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH14 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH15 : (0 <= boat)) (PreH16 : (boat < n)) (PreH17 : (0 <= head)) (PreH18 : (head <= tail)) (PreH19 : (tail <= total)) (PreH20 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH21 : (limit = tail)) (PreH22 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH23 : ((-86399) <= threshold)) (PreH24 : (threshold <= 999913600)) (PreH25 : (0 <= distinct)) (PreH26 : (distinct <= (tail - head ))) (PreH27 : (CountryWindow co fl head tail distinct )) (PreH28 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH30 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) )
  **  ((( &( "head" ) )) # Int  |-> (head + 1 ))
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> (distinct - 1 ))
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  EX (fl_2: (@list Z))  (al_2: (@list Z))  (c_2: Z)  (boat_2: Z)  (head_2: Z)  (tail_2: Z)  (limit_2: Z)  (threshold_2: Z)  (distinct_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c_2 = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat_2) ”
  &&  “ (boat_2 < n) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (tail_2 <= total) ”
  &&  “ (tail_2 = ((@Znth Z) ((boat_2 + 1 )) (se) (0))) ”
  &&  “ (limit_2 = tail_2) ”
  &&  “ (threshold_2 = (((@Znth Z) (boat_2) (st) (0)) - 86400 )) ”
  &&  “ ((-86399) <= threshold_2) ”
  &&  “ (threshold_2 <= 999913600) ”
  &&  “ (0 <= distinct_2) ”
  &&  “ (distinct_2 <= (tail_2 - head_2 )) ”
  &&  “ (CountryWindow co fl_2 head_2 tail_2 distinct_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl_2) (0))) /\ (((@Znth Z) (j) (fl_2) (0)) <= (tail_2 - head_2 )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head_2)) -> (((@Znth Z) (p) (pt) (0)) <= threshold_2)) ”
  &&  “ (HarborAnswers st pt co al_2 boat_2 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c_2)
  **  ((( &( "boat" ) )) # Int  |-> boat_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "limit" ) )) # Int  |-> limit_2)
  **  ((( &( "threshold" ) )) # Int  |-> threshold_2)
  **  ((( &( "distinct" ) )) # Int  |-> distinct_2)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl_2 )
  **  (IntArray.seg answer 0 boat_2 al_2 )
  **  (IntArray.undef_seg answer boat_2 n )
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)))) = 100001)) (PreH7 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) = 0)) (PreH8 : (head < tail)) (PreH9 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH10 : (1 <= nation)) (PreH11 : (nation <= 100000)) (PreH12 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (0 <= total)) (PreH16 : (total <= 300000)) (PreH17 : (c = 100001)) (PreH18 : (Pre n total st se pt co )) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH20 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH21 : (0 <= boat)) (PreH22 : (boat < n)) (PreH23 : (0 <= head)) (PreH24 : (head <= tail)) (PreH25 : (tail <= total)) (PreH26 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH27 : (limit = tail)) (PreH28 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH29 : ((-86399) <= threshold)) (PreH30 : (threshold <= 999913600)) (PreH31 : (0 <= distinct)) (PreH32 : (distinct <= (tail - head ))) (PreH33 : (CountryWindow co fl head tail distinct )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH35 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH36 : (HarborAnswers st pt co al boat )),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl))) (0))) /\ (((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl))) (0)) <= (((@Znth Z) ((boat + 1 )) (se) (0)) - (head + 1 ) )))) ”
  &&  “ (CountryWindow co ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) (head + 1 ) tail (distinct - 1 ) ) ”
  &&  “ (0 <= (distinct - 1 )) ”
  &&  emp
).

Definition harbor_entail_wit_9_1_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)))) = 100001)) (PreH7 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) = 0)) (PreH8 : (head < tail)) (PreH9 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH10 : (1 <= nation)) (PreH11 : (nation <= 100000)) (PreH12 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (0 <= total)) (PreH16 : (total <= 300000)) (PreH17 : (c = 100001)) (PreH18 : (Pre n total st se pt co )) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH20 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH21 : (0 <= boat)) (PreH22 : (boat < n)) (PreH23 : (0 <= head)) (PreH24 : (head <= tail)) (PreH25 : (tail <= total)) (PreH26 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH27 : (limit = tail)) (PreH28 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH29 : ((-86399) <= threshold)) (PreH30 : (threshold <= 999913600)) (PreH31 : (0 <= distinct)) (PreH32 : (distinct <= (tail - head ))) (PreH33 : (CountryWindow co fl head tail distinct )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH35 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH36 : (HarborAnswers st pt co al boat )),
  forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl))) (0))) /\ (((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl))) (0)) <= (((@Znth Z) ((boat + 1 )) (se) (0)) - (head + 1 ) ))))
.

Definition harbor_entail_wit_9_1_split_goal_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)))) = 100001)) (PreH7 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) = 0)) (PreH8 : (head < tail)) (PreH9 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH10 : (1 <= nation)) (PreH11 : (nation <= 100000)) (PreH12 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (0 <= total)) (PreH16 : (total <= 300000)) (PreH17 : (c = 100001)) (PreH18 : (Pre n total st se pt co )) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH20 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH21 : (0 <= boat)) (PreH22 : (boat < n)) (PreH23 : (0 <= head)) (PreH24 : (head <= tail)) (PreH25 : (tail <= total)) (PreH26 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH27 : (limit = tail)) (PreH28 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH29 : ((-86399) <= threshold)) (PreH30 : (threshold <= 999913600)) (PreH31 : (0 <= distinct)) (PreH32 : (distinct <= (tail - head ))) (PreH33 : (CountryWindow co fl head tail distinct )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH35 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH36 : (HarborAnswers st pt co al boat )),
  (CountryWindow co ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) (head + 1 ) tail (distinct - 1 ) )
.

Definition harbor_entail_wit_9_1_split_goal_3 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)))) = 100001)) (PreH7 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) = 0)) (PreH8 : (head < tail)) (PreH9 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH10 : (1 <= nation)) (PreH11 : (nation <= 100000)) (PreH12 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (0 <= total)) (PreH16 : (total <= 300000)) (PreH17 : (c = 100001)) (PreH18 : (Pre n total st se pt co )) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH20 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH21 : (0 <= boat)) (PreH22 : (boat < n)) (PreH23 : (0 <= head)) (PreH24 : (head <= tail)) (PreH25 : (tail <= total)) (PreH26 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH27 : (limit = tail)) (PreH28 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH29 : ((-86399) <= threshold)) (PreH30 : (threshold <= 999913600)) (PreH31 : (0 <= distinct)) (PreH32 : (distinct <= (tail - head ))) (PreH33 : (CountryWindow co fl head tail distinct )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH35 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH36 : (HarborAnswers st pt co al boat )),
  (0 <= (distinct - 1 ))
.

Definition harbor_entail_wit_9_2 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) <> 0)) (PreH2 : (head < tail)) (PreH3 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH4 : (1 <= nation)) (PreH5 : (nation <= 100000)) (PreH6 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (0 <= total)) (PreH10 : (total <= 300000)) (PreH11 : (c = 100001)) (PreH12 : (Pre n total st se pt co )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH14 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH15 : (0 <= boat)) (PreH16 : (boat < n)) (PreH17 : (0 <= head)) (PreH18 : (head <= tail)) (PreH19 : (tail <= total)) (PreH20 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH21 : (limit = tail)) (PreH22 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH23 : ((-86399) <= threshold)) (PreH24 : (threshold <= 999913600)) (PreH25 : (0 <= distinct)) (PreH26 : (distinct <= (tail - head ))) (PreH27 : (CountryWindow co fl head tail distinct )) (PreH28 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH30 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) )
  **  ((( &( "head" ) )) # Int  |-> (head + 1 ))
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> boat)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  EX (fl_2: (@list Z))  (al_2: (@list Z))  (c_2: Z)  (boat_2: Z)  (head_2: Z)  (tail_2: Z)  (limit_2: Z)  (threshold_2: Z)  (distinct_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c_2 = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat_2) ”
  &&  “ (boat_2 < n) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (tail_2 <= total) ”
  &&  “ (tail_2 = ((@Znth Z) ((boat_2 + 1 )) (se) (0))) ”
  &&  “ (limit_2 = tail_2) ”
  &&  “ (threshold_2 = (((@Znth Z) (boat_2) (st) (0)) - 86400 )) ”
  &&  “ ((-86399) <= threshold_2) ”
  &&  “ (threshold_2 <= 999913600) ”
  &&  “ (0 <= distinct_2) ”
  &&  “ (distinct_2 <= (tail_2 - head_2 )) ”
  &&  “ (CountryWindow co fl_2 head_2 tail_2 distinct_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl_2) (0))) /\ (((@Znth Z) (j) (fl_2) (0)) <= (tail_2 - head_2 )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head_2)) -> (((@Znth Z) (p) (pt) (0)) <= threshold_2)) ”
  &&  “ (HarborAnswers st pt co al_2 boat_2 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c_2)
  **  ((( &( "boat" ) )) # Int  |-> boat_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "limit" ) )) # Int  |-> limit_2)
  **  ((( &( "threshold" ) )) # Int  |-> threshold_2)
  **  ((( &( "distinct" ) )) # Int  |-> distinct_2)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl_2 )
  **  (IntArray.seg answer 0 boat_2 al_2 )
  **  (IntArray.undef_seg answer boat_2 n )
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)))) = 100001)) (PreH7 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) <> 0)) (PreH8 : (head < tail)) (PreH9 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH10 : (1 <= nation)) (PreH11 : (nation <= 100000)) (PreH12 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (0 <= total)) (PreH16 : (total <= 300000)) (PreH17 : (c = 100001)) (PreH18 : (Pre n total st se pt co )) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH20 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH21 : (0 <= boat)) (PreH22 : (boat < n)) (PreH23 : (0 <= head)) (PreH24 : (head <= tail)) (PreH25 : (tail <= total)) (PreH26 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH27 : (limit = tail)) (PreH28 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH29 : ((-86399) <= threshold)) (PreH30 : (threshold <= 999913600)) (PreH31 : (0 <= distinct)) (PreH32 : (distinct <= (tail - head ))) (PreH33 : (CountryWindow co fl head tail distinct )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH35 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH36 : (HarborAnswers st pt co al boat )),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl))) (0))) /\ (((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl))) (0)) <= (((@Znth Z) ((boat + 1 )) (se) (0)) - (head + 1 ) )))) ”
  &&  “ (CountryWindow co ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) (head + 1 ) tail distinct ) ”
  &&  “ (distinct <= (tail - (head + 1 ) )) ”
  &&  emp
).

Definition harbor_entail_wit_9_2_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)))) = 100001)) (PreH7 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) <> 0)) (PreH8 : (head < tail)) (PreH9 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH10 : (1 <= nation)) (PreH11 : (nation <= 100000)) (PreH12 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (0 <= total)) (PreH16 : (total <= 300000)) (PreH17 : (c = 100001)) (PreH18 : (Pre n total st se pt co )) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH20 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH21 : (0 <= boat)) (PreH22 : (boat < n)) (PreH23 : (0 <= head)) (PreH24 : (head <= tail)) (PreH25 : (tail <= total)) (PreH26 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH27 : (limit = tail)) (PreH28 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH29 : ((-86399) <= threshold)) (PreH30 : (threshold <= 999913600)) (PreH31 : (0 <= distinct)) (PreH32 : (distinct <= (tail - head ))) (PreH33 : (CountryWindow co fl head tail distinct )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH35 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH36 : (HarborAnswers st pt co al boat )),
  forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl))) (0))) /\ (((@Znth Z) (j) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl))) (0)) <= (((@Znth Z) ((boat + 1 )) (se) (0)) - (head + 1 ) ))))
.

Definition harbor_entail_wit_9_2_split_goal_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)))) = 100001)) (PreH7 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) <> 0)) (PreH8 : (head < tail)) (PreH9 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH10 : (1 <= nation)) (PreH11 : (nation <= 100000)) (PreH12 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (0 <= total)) (PreH16 : (total <= 300000)) (PreH17 : (c = 100001)) (PreH18 : (Pre n total st se pt co )) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH20 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH21 : (0 <= boat)) (PreH22 : (boat < n)) (PreH23 : (0 <= head)) (PreH24 : (head <= tail)) (PreH25 : (tail <= total)) (PreH26 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH27 : (limit = tail)) (PreH28 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH29 : ((-86399) <= threshold)) (PreH30 : (threshold <= 999913600)) (PreH31 : (0 <= distinct)) (PreH32 : (distinct <= (tail - head ))) (PreH33 : (CountryWindow co fl head tail distinct )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH35 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH36 : (HarborAnswers st pt co al boat )),
  (CountryWindow co ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) (head + 1 ) tail distinct )
.

Definition harbor_entail_wit_9_2_split_goal_3 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (al)) = (boat - 0 ))) (PreH2 : (((@Zlength Z) (co)) = total)) (PreH3 : (((@Zlength Z) (pt)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)))) = 100001)) (PreH7 : ((Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0) <> 0)) (PreH8 : (head < tail)) (PreH9 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH10 : (1 <= nation)) (PreH11 : (nation <= 100000)) (PreH12 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (0 <= total)) (PreH16 : (total <= 300000)) (PreH17 : (c = 100001)) (PreH18 : (Pre n total st se pt co )) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH20 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH21 : (0 <= boat)) (PreH22 : (boat < n)) (PreH23 : (0 <= head)) (PreH24 : (head <= tail)) (PreH25 : (tail <= total)) (PreH26 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH27 : (limit = tail)) (PreH28 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH29 : ((-86399) <= threshold)) (PreH30 : (threshold <= 999913600)) (PreH31 : (0 <= distinct)) (PreH32 : (distinct <= (tail - head ))) (PreH33 : (CountryWindow co fl head tail distinct )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH35 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH36 : (HarborAnswers st pt co al boat )),
  (distinct <= (tail - (head + 1 ) ))
.

Definition harbor_entail_wit_10_1 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat < n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (tail <= total)) (PreH15 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH16 : (limit = tail)) (PreH17 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH18 : ((-86399) <= threshold)) (PreH19 : (threshold <= 999913600)) (PreH20 : (0 <= distinct)) (PreH21 : (distinct <= (tail - head ))) (PreH22 : (CountryWindow co fl head tail distinct )) (PreH23 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH25 : (HarborAnswers st pt co al boat )),
  (IntArray.seg answer 0 (boat + 1 ) ((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))) )
  **  (IntArray.undef_seg answer (boat + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> (boat + 1 ))
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
|--
  EX (fl_2: (@list Z))  (al_2: (@list Z))  (c_2: Z)  (boat_2: Z)  (head_2: Z)  (tail_2: Z)  (distinct_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c_2 = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat_2) ”
  &&  “ (boat_2 <= n) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (tail_2 <= total) ”
  &&  “ (tail_2 = ((@Znth Z) (boat_2) (se) (0))) ”
  &&  “ (0 <= distinct_2) ”
  &&  “ (distinct_2 <= (tail_2 - head_2 )) ”
  &&  “ (CountryWindow co fl_2 head_2 tail_2 distinct_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl_2) (0))) /\ (((@Znth Z) (j) (fl_2) (0)) <= (tail_2 - head_2 )))) ”
  &&  “ ((boat_2 = 0) -> (head_2 = 0)) ”
  &&  “ ((0 < boat_2) -> forall (p : Z), (((0 <= p) /\ (p < head_2)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) ((boat_2 - 1 )) (st) (0)) - 86400 )))) ”
  &&  “ (HarborAnswers st pt co al_2 boat_2 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c_2)
  **  ((( &( "boat" ) )) # Int  |-> boat_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "distinct" ) )) # Int  |-> distinct_2)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl_2 )
  **  (IntArray.seg answer 0 boat_2 al_2 )
  **  (IntArray.undef_seg answer boat_2 n )
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))))) = ((boat + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (co)) = total)) (PreH4 : (((@Zlength Z) (pt)) = total)) (PreH5 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (st)) = n)) (PreH7 : (head >= tail)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= total)) (PreH11 : (total <= 300000)) (PreH12 : (c = 100001)) (PreH13 : (Pre n total st se pt co )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH16 : (0 <= boat)) (PreH17 : (boat < n)) (PreH18 : (0 <= head)) (PreH19 : (head <= tail)) (PreH20 : (tail <= total)) (PreH21 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (limit = tail)) (PreH23 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH24 : ((-86399) <= threshold)) (PreH25 : (threshold <= 999913600)) (PreH26 : (0 <= distinct)) (PreH27 : (distinct <= (tail - head ))) (PreH28 : (CountryWindow co fl head tail distinct )) (PreH29 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH31 : (HarborAnswers st pt co al boat )),
  TT && emp 
|--
  “ (HarborAnswers st pt co ((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))) (boat + 1 ) ) ”
  &&  “ ((0 < (boat + 1 )) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (((boat + 1 ) - 1 )) (st) (0)) - 86400 )))) ”
  &&  emp
).

Definition harbor_entail_wit_10_1_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))))) = ((boat + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (co)) = total)) (PreH4 : (((@Zlength Z) (pt)) = total)) (PreH5 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (st)) = n)) (PreH7 : (head >= tail)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= total)) (PreH11 : (total <= 300000)) (PreH12 : (c = 100001)) (PreH13 : (Pre n total st se pt co )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH16 : (0 <= boat)) (PreH17 : (boat < n)) (PreH18 : (0 <= head)) (PreH19 : (head <= tail)) (PreH20 : (tail <= total)) (PreH21 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (limit = tail)) (PreH23 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH24 : ((-86399) <= threshold)) (PreH25 : (threshold <= 999913600)) (PreH26 : (0 <= distinct)) (PreH27 : (distinct <= (tail - head ))) (PreH28 : (CountryWindow co fl head tail distinct )) (PreH29 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH31 : (HarborAnswers st pt co al boat )),
  (HarborAnswers st pt co ((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))) (boat + 1 ) )
.

Definition harbor_entail_wit_10_1_split_goal_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))))) = ((boat + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (co)) = total)) (PreH4 : (((@Zlength Z) (pt)) = total)) (PreH5 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (st)) = n)) (PreH7 : (head >= tail)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (0 <= total)) (PreH11 : (total <= 300000)) (PreH12 : (c = 100001)) (PreH13 : (Pre n total st se pt co )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH16 : (0 <= boat)) (PreH17 : (boat < n)) (PreH18 : (0 <= head)) (PreH19 : (head <= tail)) (PreH20 : (tail <= total)) (PreH21 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (limit = tail)) (PreH23 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH24 : ((-86399) <= threshold)) (PreH25 : (threshold <= 999913600)) (PreH26 : (0 <= distinct)) (PreH27 : (distinct <= (tail - head ))) (PreH28 : (CountryWindow co fl head tail distinct )) (PreH29 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH31 : (HarborAnswers st pt co al boat )),
  ((0 < (boat + 1 )) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (((boat + 1 ) - 1 )) (st) (0)) - 86400 ))))
.

Definition harbor_entail_wit_10_2 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : ((Znth head pt 0) > threshold)) (PreH2 : (head < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= total)) (PreH6 : (total <= 300000)) (PreH7 : (c = 100001)) (PreH8 : (Pre n total st se pt co )) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH10 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH11 : (0 <= boat)) (PreH12 : (boat < n)) (PreH13 : (0 <= head)) (PreH14 : (head <= tail)) (PreH15 : (tail <= total)) (PreH16 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH17 : (limit = tail)) (PreH18 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH19 : ((-86399) <= threshold)) (PreH20 : (threshold <= 999913600)) (PreH21 : (0 <= distinct)) (PreH22 : (distinct <= (tail - head ))) (PreH23 : (CountryWindow co fl head tail distinct )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH26 : (HarborAnswers st pt co al boat )),
  (IntArray.seg answer 0 (boat + 1 ) ((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))) )
  **  (IntArray.undef_seg answer (boat + 1 ) n )
  **  (IntArray.full passenger_time total pt )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "boat" ) )) # Int  |-> (boat + 1 ))
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "distinct" ) )) # Int  |-> distinct)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
|--
  EX (fl_2: (@list Z))  (al_2: (@list Z))  (c_2: Z)  (boat_2: Z)  (head_2: Z)  (tail_2: Z)  (distinct_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c_2 = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat_2) ”
  &&  “ (boat_2 <= n) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (tail_2 <= total) ”
  &&  “ (tail_2 = ((@Znth Z) (boat_2) (se) (0))) ”
  &&  “ (0 <= distinct_2) ”
  &&  “ (distinct_2 <= (tail_2 - head_2 )) ”
  &&  “ (CountryWindow co fl_2 head_2 tail_2 distinct_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl_2) (0))) /\ (((@Znth Z) (j) (fl_2) (0)) <= (tail_2 - head_2 )))) ”
  &&  “ ((boat_2 = 0) -> (head_2 = 0)) ”
  &&  “ ((0 < boat_2) -> forall (p : Z), (((0 <= p) /\ (p < head_2)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) ((boat_2 - 1 )) (st) (0)) - 86400 )))) ”
  &&  “ (HarborAnswers st pt co al_2 boat_2 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "ship_time" ) )) # Ptr  |-> ship_time)
  **  ((( &( "ship_end" ) )) # Ptr  |-> ship_end)
  **  ((( &( "passenger_time" ) )) # Ptr  |-> passenger_time)
  **  ((( &( "country" ) )) # Ptr  |-> country)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "c" ) )) # Int  |-> c_2)
  **  ((( &( "boat" ) )) # Int  |-> boat_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "distinct" ) )) # Int  |-> distinct_2)
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl_2 )
  **  (IntArray.seg answer 0 boat_2 al_2 )
  **  (IntArray.undef_seg answer boat_2 n )
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))))) = ((boat + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (co)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (pt)) = total)) (PreH7 : ((Znth head pt 0) > threshold)) (PreH8 : (head < tail)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (0 <= total)) (PreH12 : (total <= 300000)) (PreH13 : (c = 100001)) (PreH14 : (Pre n total st se pt co )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH16 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH17 : (0 <= boat)) (PreH18 : (boat < n)) (PreH19 : (0 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= total)) (PreH22 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH23 : (limit = tail)) (PreH24 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH25 : ((-86399) <= threshold)) (PreH26 : (threshold <= 999913600)) (PreH27 : (0 <= distinct)) (PreH28 : (distinct <= (tail - head ))) (PreH29 : (CountryWindow co fl head tail distinct )) (PreH30 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH32 : (HarborAnswers st pt co al boat )),
  TT && emp 
|--
  “ (HarborAnswers st pt co ((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))) (boat + 1 ) ) ”
  &&  “ ((0 < (boat + 1 )) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (((boat + 1 ) - 1 )) (st) (0)) - 86400 )))) ”
  &&  emp
).

Definition harbor_entail_wit_10_2_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))))) = ((boat + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (co)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (pt)) = total)) (PreH7 : ((Znth head pt 0) > threshold)) (PreH8 : (head < tail)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (0 <= total)) (PreH12 : (total <= 300000)) (PreH13 : (c = 100001)) (PreH14 : (Pre n total st se pt co )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH16 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH17 : (0 <= boat)) (PreH18 : (boat < n)) (PreH19 : (0 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= total)) (PreH22 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH23 : (limit = tail)) (PreH24 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH25 : ((-86399) <= threshold)) (PreH26 : (threshold <= 999913600)) (PreH27 : (0 <= distinct)) (PreH28 : (distinct <= (tail - head ))) (PreH29 : (CountryWindow co fl head tail distinct )) (PreH30 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH32 : (HarborAnswers st pt co al boat )),
  (HarborAnswers st pt co ((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))) (boat + 1 ) )
.

Definition harbor_entail_wit_10_2_split_goal_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (al) (((@cons Z) (distinct) ((@nil Z))))))) = ((boat + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (fl)) = 100001)) (PreH3 : (((@Zlength Z) (co)) = total)) (PreH4 : (((@Zlength Z) (se)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (st)) = n)) (PreH6 : (((@Zlength Z) (pt)) = total)) (PreH7 : ((Znth head pt 0) > threshold)) (PreH8 : (head < tail)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (0 <= total)) (PreH12 : (total <= 300000)) (PreH13 : (c = 100001)) (PreH14 : (Pre n total st se pt co )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH16 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH17 : (0 <= boat)) (PreH18 : (boat < n)) (PreH19 : (0 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= total)) (PreH22 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH23 : (limit = tail)) (PreH24 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH25 : ((-86399) <= threshold)) (PreH26 : (threshold <= 999913600)) (PreH27 : (0 <= distinct)) (PreH28 : (distinct <= (tail - head ))) (PreH29 : (CountryWindow co fl head tail distinct )) (PreH30 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH32 : (HarborAnswers st pt co al boat )),
  ((0 < (boat + 1 )) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (((boat + 1 ) - 1 )) (st) (0)) - 86400 ))))
.

Definition harbor_return_wit_1 :=
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (distinct: Z)  (PreH1 : (boat >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat <= n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (tail <= total)) (PreH15 : (tail = ((@Znth Z) (boat) (se) (0)))) (PreH16 : (0 <= distinct)) (PreH17 : (distinct <= (tail - head ))) (PreH18 : (CountryWindow co fl head tail distinct )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH20 : ((boat = 0) -> (head = 0))) (PreH21 : ((0 < boat) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) ((boat - 1 )) (st) (0)) - 86400 ))))) (PreH22 : (HarborAnswers st pt co al boat )),
  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  EX (fl_2: (@list Z))  (al_2: (@list Z)) ,
  “ (Spec st pt co al_2 ) ”
  &&  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl_2 )
  **  (IntArray.full answer n al_2 )
) \/
(
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (distinct: Z)  (PreH1 : (boat >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat <= n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (tail <= total)) (PreH15 : (tail = ((@Znth Z) (boat) (se) (0)))) (PreH16 : (0 <= distinct)) (PreH17 : (distinct <= (tail - head ))) (PreH18 : (CountryWindow co fl head tail distinct )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH20 : ((boat = 0) -> (head = 0))) (PreH21 : ((0 < boat) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) ((boat - 1 )) (st) (0)) - 86400 ))))) (PreH22 : (HarborAnswers st pt co al boat )),
  TT && emp 
|--
  “ (Spec st pt co al ) ”
  &&  emp
).

Definition harbor_return_wit_1_split_goal_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (distinct: Z)  (PreH1 : (boat >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat <= n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (tail <= total)) (PreH15 : (tail = ((@Znth Z) (boat) (se) (0)))) (PreH16 : (0 <= distinct)) (PreH17 : (distinct <= (tail - head ))) (PreH18 : (CountryWindow co fl head tail distinct )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH20 : ((boat = 0) -> (head = 0))) (PreH21 : ((0 < boat) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) ((boat - 1 )) (st) (0)) - 86400 ))))) (PreH22 : (HarborAnswers st pt co al boat )),
  (Spec st pt co al )
.

Definition harbor_partial_solve_wit_1 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (c: Z)  (PreH1 : (c <= 100000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (Pre n total st se pt co )) (PreH7 : (0 <= c)) (PreH8 : (c <= 100001)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0))),
  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg frequency 0 c fl )
  **  (IntArray.undef_seg frequency c 100001 )
  **  (IntArray.undef_full answer n )
|--
  “ (c <= 100000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 100001) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth Z) (j) (fl) (0)) = 0)) ”
  &&  (((frequency + (c * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg frequency (c + 1 ) 100001 )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg frequency 0 c fl )
  **  (IntArray.undef_full answer n )
.

Definition harbor_partial_solve_wit_2 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (distinct: Z)  (PreH1 : (boat < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat <= n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (tail <= total)) (PreH15 : (tail = ((@Znth Z) (boat) (se) (0)))) (PreH16 : (0 <= distinct)) (PreH17 : (distinct <= (tail - head ))) (PreH18 : (CountryWindow co fl head tail distinct )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH20 : ((boat = 0) -> (head = 0))) (PreH21 : ((0 < boat) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) ((boat - 1 )) (st) (0)) - 86400 ))))) (PreH22 : (HarborAnswers st pt co al boat )),
  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (boat < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat <= n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= total) ”
  &&  “ (tail = ((@Znth Z) (boat) (se) (0))) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head )))) ”
  &&  “ ((boat = 0) -> (head = 0)) ”
  &&  “ ((0 < boat) -> forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) ((boat - 1 )) (st) (0)) - 86400 )))) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  (((ship_end + ((boat + 1 ) * sizeof(INT)))) # Int  |-> (Znth (boat + 1 ) se 0))
  **  (IntArray.missing_i ship_end (boat + 1 ) 0 (n + 1 ) se )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
.

Definition harbor_partial_solve_wit_3 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (tail < limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat < n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH15 : (tail <= limit)) (PreH16 : (limit <= total)) (PreH17 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH18 : (0 <= distinct)) (PreH19 : (distinct <= (tail - head ))) (PreH20 : (CountryWindow co fl head tail distinct )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH23 : (HarborAnswers st pt co al boat )),
  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (tail < limit) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (((@Znth Z) (boat) (se) (0)) <= tail) ”
  &&  “ (tail <= limit) ”
  &&  “ (limit <= total) ”
  &&  “ (limit = ((@Znth Z) ((boat + 1 )) (se) (0))) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 ))) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  (((country + (tail * sizeof(INT)))) # Int  |-> (Znth tail co 0))
  **  (IntArray.missing_i country tail 0 total co )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
.

Definition harbor_partial_solve_wit_4 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : (tail < limit)) (PreH2 : (1 <= nation)) (PreH3 : (nation <= 100000)) (PreH4 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (0 <= total)) (PreH8 : (total <= 300000)) (PreH9 : (c = 100001)) (PreH10 : (Pre n total st se pt co )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH12 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH13 : (0 <= boat)) (PreH14 : (boat < n)) (PreH15 : (0 <= head)) (PreH16 : (head <= tail)) (PreH17 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH18 : (tail <= limit)) (PreH19 : (limit <= total)) (PreH20 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH21 : (0 <= distinct)) (PreH22 : (distinct <= (tail - head ))) (PreH23 : (CountryWindow co fl head tail distinct )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH26 : (HarborAnswers st pt co al boat )),
  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (tail < limit) ”
  &&  “ (1 <= nation) ”
  &&  “ (nation <= 100000) ”
  &&  “ (nation = ((@Znth Z) (tail) (co) (0))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (((@Znth Z) (boat) (se) (0)) <= tail) ”
  &&  “ (tail <= limit) ”
  &&  “ (limit <= total) ”
  &&  “ (limit = ((@Znth Z) ((boat + 1 )) (se) (0))) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 ))) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  (((frequency + (nation * sizeof(INT)))) # Int  |-> (Znth nation fl 0))
  **  (IntArray.missing_i frequency nation 0 100001 fl )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
.

Definition harbor_partial_solve_wit_5 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) = 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((Znth nation fl 0) = 0) ”
  &&  “ (tail < limit) ”
  &&  “ (1 <= nation) ”
  &&  “ (nation <= 100000) ”
  &&  “ (nation = ((@Znth Z) (tail) (co) (0))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (((@Znth Z) (boat) (se) (0)) <= tail) ”
  &&  “ (tail <= limit) ”
  &&  “ (limit <= total) ”
  &&  “ (limit = ((@Znth Z) ((boat + 1 )) (se) (0))) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 ))) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  (((frequency + (nation * sizeof(INT)))) # Int  |-> (Znth nation fl 0))
  **  (IntArray.missing_i frequency nation 0 100001 fl )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
.

Definition harbor_partial_solve_wit_6 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) = 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((Znth nation fl 0) = 0) ”
  &&  “ (tail < limit) ”
  &&  “ (1 <= nation) ”
  &&  “ (nation <= 100000) ”
  &&  “ (nation = ((@Znth Z) (tail) (co) (0))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (((@Znth Z) (boat) (se) (0)) <= tail) ”
  &&  “ (tail <= limit) ”
  &&  “ (limit <= total) ”
  &&  “ (limit = ((@Znth Z) ((boat + 1 )) (se) (0))) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 ))) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  (((frequency + (nation * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i frequency nation 0 100001 fl )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
.

Definition harbor_partial_solve_wit_7 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) <> 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((Znth nation fl 0) <> 0) ”
  &&  “ (tail < limit) ”
  &&  “ (1 <= nation) ”
  &&  “ (nation <= 100000) ”
  &&  “ (nation = ((@Znth Z) (tail) (co) (0))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (((@Znth Z) (boat) (se) (0)) <= tail) ”
  &&  “ (tail <= limit) ”
  &&  “ (limit <= total) ”
  &&  “ (limit = ((@Znth Z) ((boat + 1 )) (se) (0))) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 ))) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  (((frequency + (nation * sizeof(INT)))) # Int  |-> (Znth nation fl 0))
  **  (IntArray.missing_i frequency nation 0 100001 fl )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
.

Definition harbor_partial_solve_wit_8 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (tail: Z) (limit: Z) (nation: Z) (c: Z) (boat: Z) (head: Z) (distinct: Z)  (PreH1 : ((Znth nation fl 0) <> 0)) (PreH2 : (tail < limit)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (tail) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH19 : (tail <= limit)) (PreH20 : (limit <= total)) (PreH21 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH22 : (0 <= distinct)) (PreH23 : (distinct <= (tail - head ))) (PreH24 : (CountryWindow co fl head tail distinct )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH27 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((Znth nation fl 0) <> 0) ”
  &&  “ (tail < limit) ”
  &&  “ (1 <= nation) ”
  &&  “ (nation <= 100000) ”
  &&  “ (nation = ((@Znth Z) (tail) (co) (0))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (((@Znth Z) (boat) (se) (0)) <= tail) ”
  &&  “ (tail <= limit) ”
  &&  “ (limit <= total) ”
  &&  “ (limit = ((@Znth Z) ((boat + 1 )) (se) (0))) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 ))) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  (((frequency + (nation * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i frequency nation 0 100001 fl )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
.

Definition harbor_partial_solve_wit_9 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (distinct: Z)  (PreH1 : (tail >= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat < n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (((@Znth Z) (boat) (se) (0)) <= tail)) (PreH15 : (tail <= limit)) (PreH16 : (limit <= total)) (PreH17 : (limit = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH18 : (0 <= distinct)) (PreH19 : (distinct <= (tail - head ))) (PreH20 : (CountryWindow co fl head tail distinct )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 )))) (PreH23 : (HarborAnswers st pt co al boat )),
  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (tail >= limit) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (((@Znth Z) (boat) (se) (0)) <= tail) ”
  &&  “ (tail <= limit) ”
  &&  “ (limit <= total) ”
  &&  “ (limit = ((@Znth Z) ((boat + 1 )) (se) (0))) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= (((@Znth Z) (boat) (st) (0)) - 86400 ))) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  (((ship_time + (boat * sizeof(INT)))) # Int  |-> (Znth boat st 0))
  **  (IntArray.missing_i ship_time boat 0 n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
.

Definition harbor_partial_solve_wit_10 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : (head < tail)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat < n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (tail <= total)) (PreH15 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH16 : (limit = tail)) (PreH17 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH18 : ((-86399) <= threshold)) (PreH19 : (threshold <= 999913600)) (PreH20 : (0 <= distinct)) (PreH21 : (distinct <= (tail - head ))) (PreH22 : (CountryWindow co fl head tail distinct )) (PreH23 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH25 : (HarborAnswers st pt co al boat )),
  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (head < tail) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= total) ”
  &&  “ (tail = ((@Znth Z) ((boat + 1 )) (se) (0))) ”
  &&  “ (limit = tail) ”
  &&  “ (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 )) ”
  &&  “ ((-86399) <= threshold) ”
  &&  “ (threshold <= 999913600) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold)) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  (((passenger_time + (head * sizeof(INT)))) # Int  |-> (Znth head pt 0))
  **  (IntArray.missing_i passenger_time head 0 total pt )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
.

Definition harbor_partial_solve_wit_11 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : ((Znth head pt 0) <= threshold)) (PreH2 : (head < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= total)) (PreH6 : (total <= 300000)) (PreH7 : (c = 100001)) (PreH8 : (Pre n total st se pt co )) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH10 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH11 : (0 <= boat)) (PreH12 : (boat < n)) (PreH13 : (0 <= head)) (PreH14 : (head <= tail)) (PreH15 : (tail <= total)) (PreH16 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH17 : (limit = tail)) (PreH18 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH19 : ((-86399) <= threshold)) (PreH20 : (threshold <= 999913600)) (PreH21 : (0 <= distinct)) (PreH22 : (distinct <= (tail - head ))) (PreH23 : (CountryWindow co fl head tail distinct )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH26 : (HarborAnswers st pt co al boat )),
  (IntArray.full passenger_time total pt )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((Znth head pt 0) <= threshold) ”
  &&  “ (head < tail) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= total) ”
  &&  “ (tail = ((@Znth Z) ((boat + 1 )) (se) (0))) ”
  &&  “ (limit = tail) ”
  &&  “ (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 )) ”
  &&  “ ((-86399) <= threshold) ”
  &&  “ (threshold <= 999913600) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold)) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  (((country + (head * sizeof(INT)))) # Int  |-> (Znth head co 0))
  **  (IntArray.missing_i country head 0 total co )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
.

Definition harbor_partial_solve_wit_12 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (head < tail)) (PreH2 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (tail <= total)) (PreH19 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH20 : (limit = tail)) (PreH21 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH22 : ((-86399) <= threshold)) (PreH23 : (threshold <= 999913600)) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH29 : (HarborAnswers st pt co al boat )),
  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (head < tail) ”
  &&  “ (((@Znth Z) (head) (pt) (0)) <= threshold) ”
  &&  “ (1 <= nation) ”
  &&  “ (nation <= 100000) ”
  &&  “ (nation = ((@Znth Z) (head) (co) (0))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= total) ”
  &&  “ (tail = ((@Znth Z) ((boat + 1 )) (se) (0))) ”
  &&  “ (limit = tail) ”
  &&  “ (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 )) ”
  &&  “ ((-86399) <= threshold) ”
  &&  “ (threshold <= 999913600) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold)) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  (((frequency + (nation * sizeof(INT)))) # Int  |-> (Znth nation fl 0))
  **  (IntArray.missing_i frequency nation 0 100001 fl )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
.

Definition harbor_partial_solve_wit_13 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (head < tail)) (PreH2 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (tail <= total)) (PreH19 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH20 : (limit = tail)) (PreH21 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH22 : ((-86399) <= threshold)) (PreH23 : (threshold <= 999913600)) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH29 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 fl )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (head < tail) ”
  &&  “ (((@Znth Z) (head) (pt) (0)) <= threshold) ”
  &&  “ (1 <= nation) ”
  &&  “ (nation <= 100000) ”
  &&  “ (nation = ((@Znth Z) (head) (co) (0))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= total) ”
  &&  “ (tail = ((@Znth Z) ((boat + 1 )) (se) (0))) ”
  &&  “ (limit = tail) ”
  &&  “ (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 )) ”
  &&  “ ((-86399) <= threshold) ”
  &&  “ (threshold <= 999913600) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold)) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  (((frequency + (nation * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i frequency nation 0 100001 fl )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
.

Definition harbor_partial_solve_wit_14 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (head: Z) (tail: Z) (threshold: Z) (nation: Z) (c: Z) (boat: Z) (limit: Z) (distinct: Z)  (PreH1 : (head < tail)) (PreH2 : (((@Znth Z) (head) (pt) (0)) <= threshold)) (PreH3 : (1 <= nation)) (PreH4 : (nation <= 100000)) (PreH5 : (nation = ((@Znth Z) (head) (co) (0)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= total)) (PreH9 : (total <= 300000)) (PreH10 : (c = 100001)) (PreH11 : (Pre n total st se pt co )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH14 : (0 <= boat)) (PreH15 : (boat < n)) (PreH16 : (0 <= head)) (PreH17 : (head <= tail)) (PreH18 : (tail <= total)) (PreH19 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH20 : (limit = tail)) (PreH21 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH22 : ((-86399) <= threshold)) (PreH23 : (threshold <= 999913600)) (PreH24 : (0 <= distinct)) (PreH25 : (distinct <= (tail - head ))) (PreH26 : (CountryWindow co fl head tail distinct )) (PreH27 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH29 : (HarborAnswers st pt co al boat )),
  (IntArray.full frequency 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (head < tail) ”
  &&  “ (((@Znth Z) (head) (pt) (0)) <= threshold) ”
  &&  “ (1 <= nation) ”
  &&  “ (nation <= 100000) ”
  &&  “ (nation = ((@Znth Z) (head) (co) (0))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= total) ”
  &&  “ (tail = ((@Znth Z) ((boat + 1 )) (se) (0))) ”
  &&  “ (limit = tail) ”
  &&  “ (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 )) ”
  &&  “ ((-86399) <= threshold) ”
  &&  “ (threshold <= 999913600) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold)) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  (((frequency + (nation * sizeof(INT)))) # Int  |-> (Znth nation ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) 0))
  **  (IntArray.missing_i frequency nation 0 100001 ((@replace_Znth Z) (nation) (((Znth nation fl 0) - 1 )) (fl)) )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
.

Definition harbor_partial_solve_wit_15 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= total)) (PreH5 : (total <= 300000)) (PreH6 : (c = 100001)) (PreH7 : (Pre n total st se pt co )) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH10 : (0 <= boat)) (PreH11 : (boat < n)) (PreH12 : (0 <= head)) (PreH13 : (head <= tail)) (PreH14 : (tail <= total)) (PreH15 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH16 : (limit = tail)) (PreH17 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH18 : ((-86399) <= threshold)) (PreH19 : (threshold <= 999913600)) (PreH20 : (0 <= distinct)) (PreH21 : (distinct <= (tail - head ))) (PreH22 : (CountryWindow co fl head tail distinct )) (PreH23 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH25 : (HarborAnswers st pt co al boat )),
  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ (head >= tail) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= total) ”
  &&  “ (tail = ((@Znth Z) ((boat + 1 )) (se) (0))) ”
  &&  “ (limit = tail) ”
  &&  “ (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 )) ”
  &&  “ ((-86399) <= threshold) ”
  &&  “ (threshold <= 999913600) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold)) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  (((answer + (boat * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg answer (boat + 1 ) n )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
.

Definition harbor_partial_solve_wit_16 :=
forall (st: (@list Z)) (se: (@list Z)) (pt: (@list Z)) (co: (@list Z)) (n: Z) (total: Z) (ship_time: Z) (ship_end: Z) (passenger_time: Z) (country: Z) (frequency: Z) (answer: Z) (fl: (@list Z)) (al: (@list Z)) (c: Z) (boat: Z) (head: Z) (tail: Z) (limit: Z) (threshold: Z) (distinct: Z)  (PreH1 : ((Znth head pt 0) > threshold)) (PreH2 : (head < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= total)) (PreH6 : (total <= 300000)) (PreH7 : (c = 100001)) (PreH8 : (Pre n total st se pt co )) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000)))) (PreH10 : forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000)))) (PreH11 : (0 <= boat)) (PreH12 : (boat < n)) (PreH13 : (0 <= head)) (PreH14 : (head <= tail)) (PreH15 : (tail <= total)) (PreH16 : (tail = ((@Znth Z) ((boat + 1 )) (se) (0)))) (PreH17 : (limit = tail)) (PreH18 : (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 ))) (PreH19 : ((-86399) <= threshold)) (PreH20 : (threshold <= 999913600)) (PreH21 : (0 <= distinct)) (PreH22 : (distinct <= (tail - head ))) (PreH23 : (CountryWindow co fl head tail distinct )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head ))))) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold))) (PreH26 : (HarborAnswers st pt co al boat )),
  (IntArray.full passenger_time total pt )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
  **  (IntArray.undef_seg answer boat n )
|--
  “ ((Znth head pt 0) > threshold) ”
  &&  “ (head < tail) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (c = 100001) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((1 <= ((@Znth Z) (p) (co) (0))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ (0 <= boat) ”
  &&  “ (boat < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= total) ”
  &&  “ (tail = ((@Znth Z) ((boat + 1 )) (se) (0))) ”
  &&  “ (limit = tail) ”
  &&  “ (threshold = (((@Znth Z) (boat) (st) (0)) - 86400 )) ”
  &&  “ ((-86399) <= threshold) ”
  &&  “ (threshold <= 999913600) ”
  &&  “ (0 <= distinct) ”
  &&  “ (distinct <= (tail - head )) ”
  &&  “ (CountryWindow co fl head tail distinct ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= 100000)) -> ((0 <= ((@Znth Z) (j) (fl) (0))) /\ (((@Znth Z) (j) (fl) (0)) <= (tail - head )))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < head)) -> (((@Znth Z) (p) (pt) (0)) <= threshold)) ”
  &&  “ (HarborAnswers st pt co al boat ) ”
  &&  (((answer + (boat * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg answer (boat + 1 ) n )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.seg answer 0 boat al )
.

Module Type VC_Correct.


Axiom proof_of_harbor_safety_wit_1 : harbor_safety_wit_1.
Axiom proof_of_harbor_safety_wit_2 : harbor_safety_wit_2.
Axiom proof_of_harbor_safety_wit_3 : harbor_safety_wit_3.
Axiom proof_of_harbor_safety_wit_4 : harbor_safety_wit_4.
Axiom proof_of_harbor_safety_wit_5 : harbor_safety_wit_5.
Axiom proof_of_harbor_safety_wit_6 : harbor_safety_wit_6.
Axiom proof_of_harbor_safety_wit_7 : harbor_safety_wit_7.
Axiom proof_of_harbor_safety_wit_8 : harbor_safety_wit_8.
Axiom proof_of_harbor_safety_wit_9 : harbor_safety_wit_9.
Axiom proof_of_harbor_safety_wit_10 : harbor_safety_wit_10.
Axiom proof_of_harbor_safety_wit_11 : harbor_safety_wit_11.
Axiom proof_of_harbor_safety_wit_12 : harbor_safety_wit_12.
Axiom proof_of_harbor_safety_wit_13 : harbor_safety_wit_13.
Axiom proof_of_harbor_safety_wit_14 : harbor_safety_wit_14.
Axiom proof_of_harbor_safety_wit_15 : harbor_safety_wit_15.
Axiom proof_of_harbor_safety_wit_16 : harbor_safety_wit_16.
Axiom proof_of_harbor_safety_wit_17 : harbor_safety_wit_17.
Axiom proof_of_harbor_safety_wit_18 : harbor_safety_wit_18.
Axiom proof_of_harbor_safety_wit_19 : harbor_safety_wit_19.
Axiom proof_of_harbor_safety_wit_20 : harbor_safety_wit_20.
Axiom proof_of_harbor_safety_wit_21 : harbor_safety_wit_21.
Axiom proof_of_harbor_safety_wit_22 : harbor_safety_wit_22.
Axiom proof_of_harbor_safety_wit_23 : harbor_safety_wit_23.
Axiom proof_of_harbor_safety_wit_24 : harbor_safety_wit_24.
Axiom proof_of_harbor_safety_wit_25 : harbor_safety_wit_25.
Axiom proof_of_harbor_safety_wit_26 : harbor_safety_wit_26.
Axiom proof_of_harbor_safety_wit_27 : harbor_safety_wit_27.
Axiom proof_of_harbor_safety_wit_28 : harbor_safety_wit_28.
Axiom proof_of_harbor_safety_wit_29 : harbor_safety_wit_29.
Axiom proof_of_harbor_safety_wit_30 : harbor_safety_wit_30.
Axiom proof_of_harbor_safety_wit_31 : harbor_safety_wit_31.
Axiom proof_of_harbor_safety_wit_32 : harbor_safety_wit_32.
Axiom proof_of_harbor_safety_wit_33 : harbor_safety_wit_33.
Axiom proof_of_harbor_safety_wit_34 : harbor_safety_wit_34.
Axiom proof_of_harbor_safety_wit_35 : harbor_safety_wit_35.
Axiom proof_of_harbor_safety_wit_36 : harbor_safety_wit_36.
Axiom proof_of_harbor_safety_wit_37 : harbor_safety_wit_37.
Axiom proof_of_harbor_entail_wit_1 : harbor_entail_wit_1.
Axiom proof_of_harbor_entail_wit_2 : harbor_entail_wit_2.
Axiom proof_of_harbor_entail_wit_3 : harbor_entail_wit_3.
Axiom proof_of_harbor_entail_wit_4 : harbor_entail_wit_4.
Axiom proof_of_harbor_entail_wit_5 : harbor_entail_wit_5.
Axiom proof_of_harbor_entail_wit_6_1 : harbor_entail_wit_6_1.
Axiom proof_of_harbor_entail_wit_6_2 : harbor_entail_wit_6_2.
Axiom proof_of_harbor_entail_wit_7 : harbor_entail_wit_7.
Axiom proof_of_harbor_entail_wit_8 : harbor_entail_wit_8.
Axiom proof_of_harbor_entail_wit_9_1 : harbor_entail_wit_9_1.
Axiom proof_of_harbor_entail_wit_9_2 : harbor_entail_wit_9_2.
Axiom proof_of_harbor_entail_wit_10_1 : harbor_entail_wit_10_1.
Axiom proof_of_harbor_entail_wit_10_2 : harbor_entail_wit_10_2.
Axiom proof_of_harbor_return_wit_1 : harbor_return_wit_1.
Axiom proof_of_harbor_partial_solve_wit_1 : harbor_partial_solve_wit_1.
Axiom proof_of_harbor_partial_solve_wit_2 : harbor_partial_solve_wit_2.
Axiom proof_of_harbor_partial_solve_wit_3 : harbor_partial_solve_wit_3.
Axiom proof_of_harbor_partial_solve_wit_4 : harbor_partial_solve_wit_4.
Axiom proof_of_harbor_partial_solve_wit_5 : harbor_partial_solve_wit_5.
Axiom proof_of_harbor_partial_solve_wit_6 : harbor_partial_solve_wit_6.
Axiom proof_of_harbor_partial_solve_wit_7 : harbor_partial_solve_wit_7.
Axiom proof_of_harbor_partial_solve_wit_8 : harbor_partial_solve_wit_8.
Axiom proof_of_harbor_partial_solve_wit_9 : harbor_partial_solve_wit_9.
Axiom proof_of_harbor_partial_solve_wit_10 : harbor_partial_solve_wit_10.
Axiom proof_of_harbor_partial_solve_wit_11 : harbor_partial_solve_wit_11.
Axiom proof_of_harbor_partial_solve_wit_12 : harbor_partial_solve_wit_12.
Axiom proof_of_harbor_partial_solve_wit_13 : harbor_partial_solve_wit_13.
Axiom proof_of_harbor_partial_solve_wit_14 : harbor_partial_solve_wit_14.
Axiom proof_of_harbor_partial_solve_wit_15 : harbor_partial_solve_wit_15.
Axiom proof_of_harbor_partial_solve_wit_16 : harbor_partial_solve_wit_16.

End VC_Correct.
