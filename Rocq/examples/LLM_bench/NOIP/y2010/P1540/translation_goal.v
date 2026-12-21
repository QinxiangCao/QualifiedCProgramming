From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1540 Require Import translation_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1540 Require Import translation_c_program_spec.
Import translation_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1540.translation_lib.
Local Open Scope sac_scope.

(*----- Function machine_translation -----*)

Definition machine_translation_safety_wit_1 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z)  (PreH1 : (1 <= capacity)) (PreH2 : (capacity <= 100)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= ((@Znth Z) (i) (article) (0))) /\ (((@Znth Z) (i) (article) (0)) <= 1000)))),
  ((( &( "head" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  (IntArray.full words n article )
  **  (IntArray.undef_full history n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition machine_translation_safety_wit_2 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z)  (PreH1 : (1 <= capacity)) (PreH2 : (capacity <= 100)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= ((@Znth Z) (i) (article) (0))) /\ (((@Znth Z) (i) (article) (0)) <= 1000)))),
  ((( &( "tail" ) )) # Int  |->_)
  **  ((( &( "head" ) )) # Int  |-> 0)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  (IntArray.full words n article )
  **  (IntArray.undef_full history n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition machine_translation_safety_wit_3 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z)  (PreH1 : (1 <= capacity)) (PreH2 : (capacity <= 100)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= ((@Znth Z) (i) (article) (0))) /\ (((@Znth Z) (i) (article) (0)) <= 1000)))),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "tail" ) )) # Int  |-> 0)
  **  ((( &( "head" ) )) # Int  |-> 0)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  (IntArray.full words n article )
  **  (IntArray.undef_full history n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition machine_translation_safety_wit_4 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (head: Z) (tail: Z)  (PreH1 : (position < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : (0 <= position)) (PreH7 : (position <= n)) (PreH8 : (0 <= head)) (PreH9 : (head <= tail)) (PreH10 : (tail <= position)) (PreH11 : ((tail - head ) <= capacity)) (PreH12 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH13 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))),
  ((( &( "found" ) )) # Int  |->_)
  **  (IntArray.full words n article )
  **  ((( &( "word" ) )) # Int  |-> (Znth position article 0))
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition machine_translation_safety_wit_5 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((Znth (scan - 0 ) inserted 0) = word)) (PreH2 : (scan < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 0)) (PreH18 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 tail inserted )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition machine_translation_safety_wit_6 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((Znth (scan - 0 ) inserted 0) = word)) (PreH2 : (scan < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 1)) (PreH18 : ((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )),
  (IntArray.seg history 0 tail inserted )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition machine_translation_safety_wit_7 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((Znth (scan - 0 ) inserted 0) = word)) (PreH2 : (scan < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 0)) (PreH18 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 tail inserted )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> 1)
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
|--
  “ ((scan + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan + 1 )) ”
.

Definition machine_translation_safety_wit_8 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((Znth (scan - 0 ) inserted 0) = word)) (PreH2 : (scan < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 0)) (PreH18 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 tail inserted )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> 1)
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition machine_translation_safety_wit_9 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((Znth (scan - 0 ) inserted 0) = word)) (PreH2 : (scan < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 1)) (PreH18 : ((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )),
  (IntArray.seg history 0 tail inserted )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> 1)
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
|--
  “ ((scan + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan + 1 )) ”
.

Definition machine_translation_safety_wit_10 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((Znth (scan - 0 ) inserted 0) = word)) (PreH2 : (scan < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 1)) (PreH18 : ((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )),
  (IntArray.seg history 0 tail inserted )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> 1)
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition machine_translation_safety_wit_11 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((Znth (scan - 0 ) inserted 0) <> word)) (PreH2 : (scan < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 0)) (PreH18 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 tail inserted )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
|--
  “ ((scan + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan + 1 )) ”
.

Definition machine_translation_safety_wit_12 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((Znth (scan - 0 ) inserted 0) <> word)) (PreH2 : (scan < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 0)) (PreH18 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 tail inserted )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition machine_translation_safety_wit_13 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((Znth (scan - 0 ) inserted 0) <> word)) (PreH2 : (scan < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 1)) (PreH18 : ((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )),
  (IntArray.seg history 0 tail inserted )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
|--
  “ ((scan + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan + 1 )) ”
.

Definition machine_translation_safety_wit_14 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((Znth (scan - 0 ) inserted 0) <> word)) (PreH2 : (scan < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 1)) (PreH18 : ((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )),
  (IntArray.seg history 0 tail inserted )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition machine_translation_safety_wit_15 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : (scan >= tail)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : (0 <= position)) (PreH7 : (position < n)) (PreH8 : (word = ((@Znth Z) (position) (article) (0)))) (PreH9 : (0 <= head)) (PreH10 : (head <= scan)) (PreH11 : (scan <= tail)) (PreH12 : (tail <= position)) (PreH13 : ((tail - head ) <= capacity)) (PreH14 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH15 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (found = 0)) (PreH17 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition machine_translation_safety_wit_16 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : (scan >= tail)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : (0 <= position)) (PreH7 : (position < n)) (PreH8 : (word = ((@Znth Z) (position) (article) (0)))) (PreH9 : (0 <= head)) (PreH10 : (head <= scan)) (PreH11 : (scan <= tail)) (PreH12 : (tail <= position)) (PreH13 : ((tail - head ) <= capacity)) (PreH14 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH15 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (found = 1)) (PreH17 : ((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition machine_translation_safety_wit_17 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : (found <> 0)) (PreH2 : (scan >= tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 0)) (PreH18 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  “ False ”
.

Definition machine_translation_safety_wit_18 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : (found = 0)) (PreH2 : (scan >= tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 1)) (PreH18 : ((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  “ False ”
.

Definition machine_translation_safety_wit_19 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : (found = 0)) (PreH2 : (scan >= tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 0)) (PreH18 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  “ ((tail - head ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tail - head )) ”
.

Definition machine_translation_safety_wit_20 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((tail - head ) = capacity)) (PreH2 : (found = 0)) (PreH3 : (scan >= tail)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position < n)) (PreH10 : (word = ((@Znth Z) (position) (article) (0)))) (PreH11 : (0 <= head)) (PreH12 : (head <= scan)) (PreH13 : (scan <= tail)) (PreH14 : (tail <= position)) (PreH15 : ((tail - head ) <= capacity)) (PreH16 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH18 : (found = 0)) (PreH19 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  “ ((head + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (head + 1 )) ”
.

Definition machine_translation_safety_wit_21 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((tail - head ) = capacity)) (PreH2 : (found = 0)) (PreH3 : (scan >= tail)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position < n)) (PreH10 : (word = ((@Znth Z) (position) (article) (0)))) (PreH11 : (0 <= head)) (PreH12 : (head <= scan)) (PreH13 : (scan <= tail)) (PreH14 : (tail <= position)) (PreH15 : ((tail - head ) <= capacity)) (PreH16 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH18 : (found = 0)) (PreH19 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition machine_translation_safety_wit_22 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((tail - head ) = capacity)) (PreH2 : (found = 0)) (PreH3 : (scan >= tail)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position < n)) (PreH10 : (word = ((@Znth Z) (position) (article) (0)))) (PreH11 : (0 <= head)) (PreH12 : (head <= scan)) (PreH13 : (scan <= tail)) (PreH14 : (tail <= position)) (PreH15 : ((tail - head ) <= capacity)) (PreH16 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH18 : (found = 0)) (PreH19 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 (tail + 1 ) ((@app Z) (inserted) (((@cons Z) (word) ((@nil Z))))) )
  **  (IntArray.undef_seg history (tail + 1 ) n )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> (head + 1 ))
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
|--
  “ ((tail + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tail + 1 )) ”
.

Definition machine_translation_safety_wit_23 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((tail - head ) = capacity)) (PreH2 : (found = 0)) (PreH3 : (scan >= tail)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position < n)) (PreH10 : (word = ((@Znth Z) (position) (article) (0)))) (PreH11 : (0 <= head)) (PreH12 : (head <= scan)) (PreH13 : (scan <= tail)) (PreH14 : (tail <= position)) (PreH15 : ((tail - head ) <= capacity)) (PreH16 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH18 : (found = 0)) (PreH19 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 (tail + 1 ) ((@app Z) (inserted) (((@cons Z) (word) ((@nil Z))))) )
  **  (IntArray.undef_seg history (tail + 1 ) n )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> (head + 1 ))
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition machine_translation_safety_wit_24 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((tail - head ) <> capacity)) (PreH2 : (found = 0)) (PreH3 : (scan >= tail)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position < n)) (PreH10 : (word = ((@Znth Z) (position) (article) (0)))) (PreH11 : (0 <= head)) (PreH12 : (head <= scan)) (PreH13 : (scan <= tail)) (PreH14 : (tail <= position)) (PreH15 : ((tail - head ) <= capacity)) (PreH16 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH18 : (found = 0)) (PreH19 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 (tail + 1 ) ((@app Z) (inserted) (((@cons Z) (word) ((@nil Z))))) )
  **  (IntArray.undef_seg history (tail + 1 ) n )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
|--
  “ ((tail + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tail + 1 )) ”
.

Definition machine_translation_safety_wit_25 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((tail - head ) <> capacity)) (PreH2 : (found = 0)) (PreH3 : (scan >= tail)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position < n)) (PreH10 : (word = ((@Znth Z) (position) (article) (0)))) (PreH11 : (0 <= head)) (PreH12 : (head <= scan)) (PreH13 : (scan <= tail)) (PreH14 : (tail <= position)) (PreH15 : ((tail - head ) <= capacity)) (PreH16 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH18 : (found = 0)) (PreH19 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 (tail + 1 ) ((@app Z) (inserted) (((@cons Z) (word) ((@nil Z))))) )
  **  (IntArray.undef_seg history (tail + 1 ) n )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition machine_translation_safety_wit_26 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((tail - head ) = capacity)) (PreH2 : (found = 0)) (PreH3 : (scan >= tail)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position < n)) (PreH10 : (word = ((@Znth Z) (position) (article) (0)))) (PreH11 : (0 <= head)) (PreH12 : (head <= scan)) (PreH13 : (scan <= tail)) (PreH14 : (tail <= position)) (PreH15 : ((tail - head ) <= capacity)) (PreH16 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH18 : (found = 0)) (PreH19 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 (tail + 1 ) ((@app Z) (inserted) (((@cons Z) (word) ((@nil Z))))) )
  **  (IntArray.undef_seg history (tail + 1 ) n )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> (head + 1 ))
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> (tail + 1 ))
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition machine_translation_safety_wit_27 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((tail - head ) = capacity)) (PreH2 : (found = 0)) (PreH3 : (scan >= tail)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position < n)) (PreH10 : (word = ((@Znth Z) (position) (article) (0)))) (PreH11 : (0 <= head)) (PreH12 : (head <= scan)) (PreH13 : (scan <= tail)) (PreH14 : (tail <= position)) (PreH15 : ((tail - head ) <= capacity)) (PreH16 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH18 : (found = 0)) (PreH19 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 (tail + 1 ) ((@app Z) (inserted) (((@cons Z) (word) ((@nil Z))))) )
  **  (IntArray.undef_seg history (tail + 1 ) n )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> (head + 1 ))
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> (tail + 1 ))
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition machine_translation_safety_wit_28 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((tail - head ) <> capacity)) (PreH2 : (found = 0)) (PreH3 : (scan >= tail)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position < n)) (PreH10 : (word = ((@Znth Z) (position) (article) (0)))) (PreH11 : (0 <= head)) (PreH12 : (head <= scan)) (PreH13 : (scan <= tail)) (PreH14 : (tail <= position)) (PreH15 : ((tail - head ) <= capacity)) (PreH16 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH18 : (found = 0)) (PreH19 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 (tail + 1 ) ((@app Z) (inserted) (((@cons Z) (word) ((@nil Z))))) )
  **  (IntArray.undef_seg history (tail + 1 ) n )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> (tail + 1 ))
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition machine_translation_safety_wit_29 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((tail - head ) <> capacity)) (PreH2 : (found = 0)) (PreH3 : (scan >= tail)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position < n)) (PreH10 : (word = ((@Znth Z) (position) (article) (0)))) (PreH11 : (0 <= head)) (PreH12 : (head <= scan)) (PreH13 : (scan <= tail)) (PreH14 : (tail <= position)) (PreH15 : ((tail - head ) <= capacity)) (PreH16 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH18 : (found = 0)) (PreH19 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 (tail + 1 ) ((@app Z) (inserted) (((@cons Z) (word) ((@nil Z))))) )
  **  (IntArray.undef_seg history (tail + 1 ) n )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> (tail + 1 ))
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition machine_translation_safety_wit_30 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : (found <> 0)) (PreH2 : (scan >= tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 1)) (PreH18 : ((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition machine_translation_safety_wit_31 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : (found <> 0)) (PreH2 : (scan >= tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 1)) (PreH18 : ((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition machine_translation_entail_wit_1 :=
(
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z)  (PreH1 : (1 <= capacity)) (PreH2 : (capacity <= 100)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= ((@Znth Z) (i) (article) (0))) /\ (((@Znth Z) (i) (article) (0)) <= 1000)))),
  ((( &( "position" ) )) # Int  |-> 0)
  **  ((( &( "tail" ) )) # Int  |-> 0)
  **  ((( &( "head" ) )) # Int  |-> 0)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  (IntArray.full words n article )
  **  (IntArray.undef_full history n )
|--
  EX (inserted: (@list Z))  (position: Z)  (head: Z)  (tail: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= position) ”
  &&  “ ((tail - head ) <= capacity) ”
  &&  “ (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article))))) ”
  &&  “ (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article))))) ”
  &&  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
) \/
(
forall (article: (@list Z)) (n: Z) (capacity: Z) (history: Z)  (PreH1 : (((@Zlength Z) (article)) = n)) (PreH2 : (1 <= capacity)) (PreH3 : (capacity <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= ((@Znth Z) (i) (article) (0))) /\ (((@Znth Z) (i) (article) (0)) <= 1000)))),
  (IntArray.undef_full history n )
|--
  EX (inserted: (@list Z)) ,
  “ (0 = (FIFOLookups (capacity) (((@sublist Z) (0) (0) (article))))) ”
  &&  “ (0 = (FIFOLookups (capacity) (((@sublist Z) (0) (0) (article))))) ”
  &&  “ (0 = (FIFOLookups (capacity) (((@sublist Z) (0) (0) (article))))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (FIFOLookups (capacity) (((@sublist Z) (0) (0) (article))))) ”
  &&  “ ((FIFOLookups (capacity) (((@sublist Z) (0) (0) (article)))) <= 0) ”
  &&  “ (((FIFOLookups (capacity) (((@sublist Z) (0) (0) (article)))) - 0 ) <= capacity) ”
  &&  “ (((@sublist Z) (0) ((FIFOLookups (capacity) (((@sublist Z) (0) (0) (article))))) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (0) (article))))) ”
  &&  (IntArray.seg history 0 (FIFOLookups (capacity) (((@sublist Z) (0) (0) (article)))) inserted )
  **  (IntArray.undef_seg history (FIFOLookups (capacity) (((@sublist Z) (0) (0) (article)))) n )
).

Definition machine_translation_entail_wit_2 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (head: Z) (tail: Z)  (PreH1 : (position < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : (0 <= position)) (PreH7 : (position <= n)) (PreH8 : (0 <= head)) (PreH9 : (head <= tail)) (PreH10 : (tail <= position)) (PreH11 : ((tail - head ) <= capacity)) (PreH12 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH13 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))),
  ((( &( "scan" ) )) # Int  |-> head)
  **  ((( &( "found" ) )) # Int  |-> 0)
  **  (IntArray.full words n article )
  **  ((( &( "word" ) )) # Int  |-> (Znth position article 0))
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  (EX (inserted_2: (@list Z))  (position_2: Z)  (word: Z)  (head_2: Z)  (scan: Z)  (tail_2: Z)  (found: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 < n) ”
  &&  “ (word = ((@Znth Z) (position_2) (article) (0))) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= scan) ”
  &&  “ (scan <= tail_2) ”
  &&  “ (tail_2 <= position_2) ”
  &&  “ ((tail_2 - head_2 ) <= capacity) ”
  &&  “ (((@sublist Z) (head_2) (tail_2) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  “ (tail_2 = (FIFOLookups (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  “ (found = 0) ”
  &&  “ ~(((@In Z) word ((@sublist Z) (head_2) (scan) (inserted_2)) )) ”
  &&  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position_2)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail_2 inserted_2 )
  **  (IntArray.undef_seg history tail_2 n ))
  ||
  (EX (inserted_2: (@list Z))  (position_3: Z)  (word_2: Z)  (head_3: Z)  (scan_2: Z)  (tail_3: Z)  (found_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position_3) ”
  &&  “ (position_3 < n) ”
  &&  “ (word_2 = ((@Znth Z) (position_3) (article) (0))) ”
  &&  “ (0 <= head_3) ”
  &&  “ (head_3 <= scan_2) ”
  &&  “ (scan_2 <= tail_3) ”
  &&  “ (tail_3 <= position_3) ”
  &&  “ ((tail_3 - head_3 ) <= capacity) ”
  &&  “ (((@sublist Z) (head_3) (tail_3) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) (position_3) (article))))) ”
  &&  “ (tail_3 = (FIFOLookups (capacity) (((@sublist Z) (0) (position_3) (article))))) ”
  &&  “ (found_2 = 1) ”
  &&  “ ((@In Z) word_2 ((@sublist Z) (head_3) (scan_2) (inserted_2)) ) ”
  &&  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position_3)
  **  ((( &( "word" ) )) # Int  |-> word_2)
  **  ((( &( "head" ) )) # Int  |-> head_3)
  **  ((( &( "scan" ) )) # Int  |-> scan_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_3)
  **  ((( &( "found" ) )) # Int  |-> found_2)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail_3 inserted_2 )
  **  (IntArray.undef_seg history tail_3 n ))
.

Definition machine_translation_entail_wit_3_1 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((Znth (scan - 0 ) inserted 0) = word)) (PreH2 : (scan < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 0)) (PreH18 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 tail inserted )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> (scan + 1 ))
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> 1)
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
|--
  (EX (inserted_2: (@list Z))  (position_2: Z)  (word_2: Z)  (head_2: Z)  (scan_2: Z)  (tail_2: Z)  (found_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 < n) ”
  &&  “ (word_2 = ((@Znth Z) (position_2) (article) (0))) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= scan_2) ”
  &&  “ (scan_2 <= tail_2) ”
  &&  “ (tail_2 <= position_2) ”
  &&  “ ((tail_2 - head_2 ) <= capacity) ”
  &&  “ (((@sublist Z) (head_2) (tail_2) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  “ (tail_2 = (FIFOLookups (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  “ (found_2 = 0) ”
  &&  “ ~(((@In Z) word_2 ((@sublist Z) (head_2) (scan_2) (inserted_2)) )) ”
  &&  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position_2)
  **  ((( &( "word" ) )) # Int  |-> word_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "scan" ) )) # Int  |-> scan_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "found" ) )) # Int  |-> found_2)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail_2 inserted_2 )
  **  (IntArray.undef_seg history tail_2 n ))
  ||
  (EX (inserted_2: (@list Z))  (position_3: Z)  (word_3: Z)  (head_3: Z)  (scan_3: Z)  (tail_3: Z)  (found_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position_3) ”
  &&  “ (position_3 < n) ”
  &&  “ (word_3 = ((@Znth Z) (position_3) (article) (0))) ”
  &&  “ (0 <= head_3) ”
  &&  “ (head_3 <= scan_3) ”
  &&  “ (scan_3 <= tail_3) ”
  &&  “ (tail_3 <= position_3) ”
  &&  “ ((tail_3 - head_3 ) <= capacity) ”
  &&  “ (((@sublist Z) (head_3) (tail_3) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) (position_3) (article))))) ”
  &&  “ (tail_3 = (FIFOLookups (capacity) (((@sublist Z) (0) (position_3) (article))))) ”
  &&  “ (found_3 = 1) ”
  &&  “ ((@In Z) word_3 ((@sublist Z) (head_3) (scan_3) (inserted_2)) ) ”
  &&  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position_3)
  **  ((( &( "word" ) )) # Int  |-> word_3)
  **  ((( &( "head" ) )) # Int  |-> head_3)
  **  ((( &( "scan" ) )) # Int  |-> scan_3)
  **  ((( &( "tail" ) )) # Int  |-> tail_3)
  **  ((( &( "found" ) )) # Int  |-> found_3)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail_3 inserted_2 )
  **  (IntArray.undef_seg history tail_3 n ))
.

Definition machine_translation_entail_wit_3_2 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((Znth (scan - 0 ) inserted 0) = word)) (PreH2 : (scan < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 1)) (PreH18 : ((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )),
  (IntArray.seg history 0 tail inserted )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> (scan + 1 ))
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> 1)
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
|--
  (EX (inserted_2: (@list Z))  (position_2: Z)  (word_2: Z)  (head_2: Z)  (scan_2: Z)  (tail_2: Z)  (found_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 < n) ”
  &&  “ (word_2 = ((@Znth Z) (position_2) (article) (0))) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= scan_2) ”
  &&  “ (scan_2 <= tail_2) ”
  &&  “ (tail_2 <= position_2) ”
  &&  “ ((tail_2 - head_2 ) <= capacity) ”
  &&  “ (((@sublist Z) (head_2) (tail_2) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  “ (tail_2 = (FIFOLookups (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  “ (found_2 = 0) ”
  &&  “ ~(((@In Z) word_2 ((@sublist Z) (head_2) (scan_2) (inserted_2)) )) ”
  &&  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position_2)
  **  ((( &( "word" ) )) # Int  |-> word_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "scan" ) )) # Int  |-> scan_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "found" ) )) # Int  |-> found_2)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail_2 inserted_2 )
  **  (IntArray.undef_seg history tail_2 n ))
  ||
  (EX (inserted_2: (@list Z))  (position_3: Z)  (word_3: Z)  (head_3: Z)  (scan_3: Z)  (tail_3: Z)  (found_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position_3) ”
  &&  “ (position_3 < n) ”
  &&  “ (word_3 = ((@Znth Z) (position_3) (article) (0))) ”
  &&  “ (0 <= head_3) ”
  &&  “ (head_3 <= scan_3) ”
  &&  “ (scan_3 <= tail_3) ”
  &&  “ (tail_3 <= position_3) ”
  &&  “ ((tail_3 - head_3 ) <= capacity) ”
  &&  “ (((@sublist Z) (head_3) (tail_3) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) (position_3) (article))))) ”
  &&  “ (tail_3 = (FIFOLookups (capacity) (((@sublist Z) (0) (position_3) (article))))) ”
  &&  “ (found_3 = 1) ”
  &&  “ ((@In Z) word_3 ((@sublist Z) (head_3) (scan_3) (inserted_2)) ) ”
  &&  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position_3)
  **  ((( &( "word" ) )) # Int  |-> word_3)
  **  ((( &( "head" ) )) # Int  |-> head_3)
  **  ((( &( "scan" ) )) # Int  |-> scan_3)
  **  ((( &( "tail" ) )) # Int  |-> tail_3)
  **  ((( &( "found" ) )) # Int  |-> found_3)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail_3 inserted_2 )
  **  (IntArray.undef_seg history tail_3 n ))
.

Definition machine_translation_entail_wit_3_3 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((Znth (scan - 0 ) inserted 0) <> word)) (PreH2 : (scan < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 0)) (PreH18 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 tail inserted )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> (scan + 1 ))
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
|--
  (EX (inserted_2: (@list Z))  (position_2: Z)  (word_2: Z)  (head_2: Z)  (scan_2: Z)  (tail_2: Z)  (found_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 < n) ”
  &&  “ (word_2 = ((@Znth Z) (position_2) (article) (0))) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= scan_2) ”
  &&  “ (scan_2 <= tail_2) ”
  &&  “ (tail_2 <= position_2) ”
  &&  “ ((tail_2 - head_2 ) <= capacity) ”
  &&  “ (((@sublist Z) (head_2) (tail_2) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  “ (tail_2 = (FIFOLookups (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  “ (found_2 = 0) ”
  &&  “ ~(((@In Z) word_2 ((@sublist Z) (head_2) (scan_2) (inserted_2)) )) ”
  &&  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position_2)
  **  ((( &( "word" ) )) # Int  |-> word_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "scan" ) )) # Int  |-> scan_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "found" ) )) # Int  |-> found_2)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail_2 inserted_2 )
  **  (IntArray.undef_seg history tail_2 n ))
  ||
  (EX (inserted_2: (@list Z))  (position_3: Z)  (word_3: Z)  (head_3: Z)  (scan_3: Z)  (tail_3: Z)  (found_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position_3) ”
  &&  “ (position_3 < n) ”
  &&  “ (word_3 = ((@Znth Z) (position_3) (article) (0))) ”
  &&  “ (0 <= head_3) ”
  &&  “ (head_3 <= scan_3) ”
  &&  “ (scan_3 <= tail_3) ”
  &&  “ (tail_3 <= position_3) ”
  &&  “ ((tail_3 - head_3 ) <= capacity) ”
  &&  “ (((@sublist Z) (head_3) (tail_3) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) (position_3) (article))))) ”
  &&  “ (tail_3 = (FIFOLookups (capacity) (((@sublist Z) (0) (position_3) (article))))) ”
  &&  “ (found_3 = 1) ”
  &&  “ ((@In Z) word_3 ((@sublist Z) (head_3) (scan_3) (inserted_2)) ) ”
  &&  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position_3)
  **  ((( &( "word" ) )) # Int  |-> word_3)
  **  ((( &( "head" ) )) # Int  |-> head_3)
  **  ((( &( "scan" ) )) # Int  |-> scan_3)
  **  ((( &( "tail" ) )) # Int  |-> tail_3)
  **  ((( &( "found" ) )) # Int  |-> found_3)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail_3 inserted_2 )
  **  (IntArray.undef_seg history tail_3 n ))
.

Definition machine_translation_entail_wit_3_4 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((Znth (scan - 0 ) inserted 0) <> word)) (PreH2 : (scan < tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 1)) (PreH18 : ((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )),
  (IntArray.seg history 0 tail inserted )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "word" ) )) # Int  |-> word)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "scan" ) )) # Int  |-> (scan + 1 ))
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
|--
  (EX (inserted_2: (@list Z))  (position_2: Z)  (word_2: Z)  (head_2: Z)  (scan_2: Z)  (tail_2: Z)  (found_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 < n) ”
  &&  “ (word_2 = ((@Znth Z) (position_2) (article) (0))) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= scan_2) ”
  &&  “ (scan_2 <= tail_2) ”
  &&  “ (tail_2 <= position_2) ”
  &&  “ ((tail_2 - head_2 ) <= capacity) ”
  &&  “ (((@sublist Z) (head_2) (tail_2) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  “ (tail_2 = (FIFOLookups (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  “ (found_2 = 0) ”
  &&  “ ~(((@In Z) word_2 ((@sublist Z) (head_2) (scan_2) (inserted_2)) )) ”
  &&  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position_2)
  **  ((( &( "word" ) )) # Int  |-> word_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "scan" ) )) # Int  |-> scan_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "found" ) )) # Int  |-> found_2)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail_2 inserted_2 )
  **  (IntArray.undef_seg history tail_2 n ))
  ||
  (EX (inserted_2: (@list Z))  (position_3: Z)  (word_3: Z)  (head_3: Z)  (scan_3: Z)  (tail_3: Z)  (found_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position_3) ”
  &&  “ (position_3 < n) ”
  &&  “ (word_3 = ((@Znth Z) (position_3) (article) (0))) ”
  &&  “ (0 <= head_3) ”
  &&  “ (head_3 <= scan_3) ”
  &&  “ (scan_3 <= tail_3) ”
  &&  “ (tail_3 <= position_3) ”
  &&  “ ((tail_3 - head_3 ) <= capacity) ”
  &&  “ (((@sublist Z) (head_3) (tail_3) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) (position_3) (article))))) ”
  &&  “ (tail_3 = (FIFOLookups (capacity) (((@sublist Z) (0) (position_3) (article))))) ”
  &&  “ (found_3 = 1) ”
  &&  “ ((@In Z) word_3 ((@sublist Z) (head_3) (scan_3) (inserted_2)) ) ”
  &&  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position_3)
  **  ((( &( "word" ) )) # Int  |-> word_3)
  **  ((( &( "head" ) )) # Int  |-> head_3)
  **  ((( &( "scan" ) )) # Int  |-> scan_3)
  **  ((( &( "tail" ) )) # Int  |-> tail_3)
  **  ((( &( "found" ) )) # Int  |-> found_3)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail_3 inserted_2 )
  **  (IntArray.undef_seg history tail_3 n ))
.

Definition machine_translation_entail_wit_4_1 :=
(
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((tail - head ) = capacity)) (PreH2 : (found = 0)) (PreH3 : (scan >= tail)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position < n)) (PreH10 : (word = ((@Znth Z) (position) (article) (0)))) (PreH11 : (0 <= head)) (PreH12 : (head <= scan)) (PreH13 : (scan <= tail)) (PreH14 : (tail <= position)) (PreH15 : ((tail - head ) <= capacity)) (PreH16 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH18 : (found = 0)) (PreH19 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 (tail + 1 ) ((@app Z) (inserted) (((@cons Z) (word) ((@nil Z))))) )
  **  (IntArray.undef_seg history (tail + 1 ) n )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> (position + 1 ))
  **  ((( &( "head" ) )) # Int  |-> (head + 1 ))
  **  ((( &( "tail" ) )) # Int  |-> (tail + 1 ))
  **  (IntArray.full words n article )
|--
  EX (inserted_2: (@list Z))  (position_2: Z)  (head_2: Z)  (tail_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= n) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (tail_2 <= position_2) ”
  &&  “ ((tail_2 - head_2 ) <= capacity) ”
  &&  “ (((@sublist Z) (head_2) (tail_2) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  “ (tail_2 = (FIFOLookups (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail_2 inserted_2 )
  **  (IntArray.undef_seg history tail_2 n )
) \/
(
forall (article: (@list Z)) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (inserted) (((@cons Z) (word) ((@nil Z))))))) = ((tail + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (article)) = n)) (PreH3 : ((tail - head ) = capacity)) (PreH4 : (found = 0)) (PreH5 : (scan >= tail)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 100)) (PreH10 : (0 <= position)) (PreH11 : (position < n)) (PreH12 : (word = ((@Znth Z) (position) (article) (0)))) (PreH13 : (0 <= head)) (PreH14 : (head <= scan)) (PreH15 : (scan <= tail)) (PreH16 : (tail <= position)) (PreH17 : ((tail - head ) <= capacity)) (PreH18 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH19 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH20 : (found = 0)) (PreH21 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 (tail + 1 ) ((@app Z) (inserted) (((@cons Z) (word) ((@nil Z))))) )
  **  (IntArray.undef_seg history (tail + 1 ) n )
|--
  EX (inserted_2: (@list Z)) ,
  “ ((tail + 1 ) = (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) ”
  &&  “ ((tail + 1 ) = (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) ”
  &&  “ ((tail + 1 ) = (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= n) ”
  &&  “ (0 <= (head + 1 )) ”
  &&  “ ((head + 1 ) <= (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) ”
  &&  “ ((FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article)))) <= (position + 1 )) ”
  &&  “ (((FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article)))) - (head + 1 ) ) <= capacity) ”
  &&  “ (((@sublist Z) ((head + 1 )) ((FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) ”
  &&  (IntArray.seg history 0 (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article)))) inserted_2 )
  **  (IntArray.undef_seg history (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article)))) n )
).

Definition machine_translation_entail_wit_4_2 :=
(
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((tail - head ) <> capacity)) (PreH2 : (found = 0)) (PreH3 : (scan >= tail)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position < n)) (PreH10 : (word = ((@Znth Z) (position) (article) (0)))) (PreH11 : (0 <= head)) (PreH12 : (head <= scan)) (PreH13 : (scan <= tail)) (PreH14 : (tail <= position)) (PreH15 : ((tail - head ) <= capacity)) (PreH16 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH18 : (found = 0)) (PreH19 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 (tail + 1 ) ((@app Z) (inserted) (((@cons Z) (word) ((@nil Z))))) )
  **  (IntArray.undef_seg history (tail + 1 ) n )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> (position + 1 ))
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> (tail + 1 ))
  **  (IntArray.full words n article )
|--
  EX (inserted_2: (@list Z))  (position_2: Z)  (head_2: Z)  (tail_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= n) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (tail_2 <= position_2) ”
  &&  “ ((tail_2 - head_2 ) <= capacity) ”
  &&  “ (((@sublist Z) (head_2) (tail_2) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  “ (tail_2 = (FIFOLookups (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail_2 inserted_2 )
  **  (IntArray.undef_seg history tail_2 n )
) \/
(
forall (article: (@list Z)) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (inserted) (((@cons Z) (word) ((@nil Z))))))) = ((tail + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (article)) = n)) (PreH3 : ((tail - head ) <> capacity)) (PreH4 : (found = 0)) (PreH5 : (scan >= tail)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 100)) (PreH10 : (0 <= position)) (PreH11 : (position < n)) (PreH12 : (word = ((@Znth Z) (position) (article) (0)))) (PreH13 : (0 <= head)) (PreH14 : (head <= scan)) (PreH15 : (scan <= tail)) (PreH16 : (tail <= position)) (PreH17 : ((tail - head ) <= capacity)) (PreH18 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH19 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH20 : (found = 0)) (PreH21 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.seg history 0 (tail + 1 ) ((@app Z) (inserted) (((@cons Z) (word) ((@nil Z))))) )
  **  (IntArray.undef_seg history (tail + 1 ) n )
|--
  EX (inserted_2: (@list Z)) ,
  “ ((tail + 1 ) = (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) ”
  &&  “ ((tail + 1 ) = (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) ”
  &&  “ ((tail + 1 ) = (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) ”
  &&  “ ((FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article)))) <= (position + 1 )) ”
  &&  “ (((FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article)))) - head ) <= capacity) ”
  &&  “ (((@sublist Z) (head) ((FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) ”
  &&  (IntArray.seg history 0 (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article)))) inserted_2 )
  **  (IntArray.undef_seg history (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article)))) n )
).

Definition machine_translation_entail_wit_4_3 :=
(
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : (found <> 0)) (PreH2 : (scan >= tail)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (word = ((@Znth Z) (position) (article) (0)))) (PreH10 : (0 <= head)) (PreH11 : (head <= scan)) (PreH12 : (scan <= tail)) (PreH13 : (tail <= position)) (PreH14 : ((tail - head ) <= capacity)) (PreH15 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (found = 1)) (PreH18 : ((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> (position + 1 ))
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  EX (inserted_2: (@list Z))  (position_2: Z)  (head_2: Z)  (tail_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= n) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (tail_2 <= position_2) ”
  &&  “ ((tail_2 - head_2 ) <= capacity) ”
  &&  “ (((@sublist Z) (head_2) (tail_2) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  “ (tail_2 = (FIFOLookups (capacity) (((@sublist Z) (0) (position_2) (article))))) ”
  &&  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "history" ) )) # Ptr  |-> history)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "position" ) )) # Int  |-> position_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail_2 inserted_2 )
  **  (IntArray.undef_seg history tail_2 n )
) \/
(
forall (article: (@list Z)) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : (((@Zlength Z) (inserted)) = (tail - 0 ))) (PreH2 : (((@Zlength Z) (article)) = n)) (PreH3 : (found <> 0)) (PreH4 : (scan >= tail)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= capacity)) (PreH8 : (capacity <= 100)) (PreH9 : (0 <= position)) (PreH10 : (position < n)) (PreH11 : (word = ((@Znth Z) (position) (article) (0)))) (PreH12 : (0 <= head)) (PreH13 : (head <= scan)) (PreH14 : (scan <= tail)) (PreH15 : (tail <= position)) (PreH16 : ((tail - head ) <= capacity)) (PreH17 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH18 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH19 : (found = 1)) (PreH20 : ((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )),
  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  EX (inserted_2: (@list Z)) ,
  “ (tail = (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) ”
  &&  “ (tail = (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) ”
  &&  “ (tail = (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) ”
  &&  “ ((FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article)))) <= (position + 1 )) ”
  &&  “ (((FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article)))) - head ) <= capacity) ”
  &&  “ (((@sublist Z) (head) ((FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) (inserted_2)) = (FIFOCache (capacity) (((@sublist Z) (0) ((position + 1 )) (article))))) ”
  &&  (IntArray.seg history 0 (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article)))) inserted_2 )
  **  (IntArray.undef_seg history (FIFOLookups (capacity) (((@sublist Z) (0) ((position + 1 )) (article)))) n )
).

Definition machine_translation_return_wit_1 :=
(
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (head: Z) (tail: Z)  (PreH1 : (position >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : (0 <= position)) (PreH7 : (position <= n)) (PreH8 : (0 <= head)) (PreH9 : (head <= tail)) (PreH10 : (tail <= position)) (PreH11 : ((tail - head ) <= capacity)) (PreH12 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH13 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))),
  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  EX (inserted_2: (@list Z)) ,
  “ (tail = (FIFOLookups (capacity) (article))) ”
  &&  “ (0 <= tail) ”
  &&  “ (tail <= n) ”
  &&  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted_2 )
  **  (IntArray.undef_seg history tail n )
) \/
(
forall (article: (@list Z)) (n: Z) (capacity: Z) (inserted: (@list Z)) (position: Z) (head: Z) (tail: Z)  (PreH1 : (((@Zlength Z) (inserted)) = (tail - 0 ))) (PreH2 : (((@Zlength Z) (article)) = n)) (PreH3 : (position >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position <= n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= position)) (PreH13 : ((tail - head ) <= capacity)) (PreH14 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH15 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))),
  TT && emp 
|--
  “ (tail = (FIFOLookups (capacity) (article))) ”
  &&  emp
).

Definition machine_translation_return_wit_1_split_goal_1 :=
forall (article: (@list Z)) (n: Z) (capacity: Z) (inserted: (@list Z)) (position: Z) (head: Z) (tail: Z)  (PreH1 : (((@Zlength Z) (inserted)) = (tail - 0 ))) (PreH2 : (((@Zlength Z) (article)) = n)) (PreH3 : (position >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position <= n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= position)) (PreH13 : ((tail - head ) <= capacity)) (PreH14 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH15 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))),
  (tail = (FIFOLookups (capacity) (article)))
.

Definition machine_translation_partial_solve_wit_1 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (head: Z) (tail: Z)  (PreH1 : (position < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : (0 <= position)) (PreH7 : (position <= n)) (PreH8 : (0 <= head)) (PreH9 : (head <= tail)) (PreH10 : (tail <= position)) (PreH11 : ((tail - head ) <= capacity)) (PreH12 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH13 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))),
  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  “ (position < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= position) ”
  &&  “ ((tail - head ) <= capacity) ”
  &&  “ (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article))))) ”
  &&  “ (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article))))) ”
  &&  (((words + (position * sizeof(INT)))) # Int  |-> (Znth position article 0))
  **  (IntArray.missing_i words position 0 n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
.

Definition machine_translation_partial_solve_wit_2 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : (scan < tail)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : (0 <= position)) (PreH7 : (position < n)) (PreH8 : (word = ((@Znth Z) (position) (article) (0)))) (PreH9 : (0 <= head)) (PreH10 : (head <= scan)) (PreH11 : (scan <= tail)) (PreH12 : (tail <= position)) (PreH13 : ((tail - head ) <= capacity)) (PreH14 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH15 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (found = 0)) (PreH17 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  “ (scan < tail) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position) ”
  &&  “ (position < n) ”
  &&  “ (word = ((@Znth Z) (position) (article) (0))) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= scan) ”
  &&  “ (scan <= tail) ”
  &&  “ (tail <= position) ”
  &&  “ ((tail - head ) <= capacity) ”
  &&  “ (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article))))) ”
  &&  “ (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article))))) ”
  &&  “ (found = 0) ”
  &&  “ ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )) ”
  &&  (((history + (scan * sizeof(INT)))) # Int  |-> (Znth (scan - 0 ) inserted 0))
  **  (IntArray.missing_i history scan 0 tail inserted )
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
.

Definition machine_translation_partial_solve_wit_3 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : (scan < tail)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : (0 <= position)) (PreH7 : (position < n)) (PreH8 : (word = ((@Znth Z) (position) (article) (0)))) (PreH9 : (0 <= head)) (PreH10 : (head <= scan)) (PreH11 : (scan <= tail)) (PreH12 : (tail <= position)) (PreH13 : ((tail - head ) <= capacity)) (PreH14 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH15 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH16 : (found = 1)) (PreH17 : ((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )),
  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  “ (scan < tail) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position) ”
  &&  “ (position < n) ”
  &&  “ (word = ((@Znth Z) (position) (article) (0))) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= scan) ”
  &&  “ (scan <= tail) ”
  &&  “ (tail <= position) ”
  &&  “ ((tail - head ) <= capacity) ”
  &&  “ (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article))))) ”
  &&  “ (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article))))) ”
  &&  “ (found = 1) ”
  &&  “ ((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ) ”
  &&  (((history + (scan * sizeof(INT)))) # Int  |-> (Znth (scan - 0 ) inserted 0))
  **  (IntArray.missing_i history scan 0 tail inserted )
  **  (IntArray.full words n article )
  **  (IntArray.undef_seg history tail n )
.

Definition machine_translation_partial_solve_wit_4 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((tail - head ) = capacity)) (PreH2 : (found = 0)) (PreH3 : (scan >= tail)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position < n)) (PreH10 : (word = ((@Znth Z) (position) (article) (0)))) (PreH11 : (0 <= head)) (PreH12 : (head <= scan)) (PreH13 : (scan <= tail)) (PreH14 : (tail <= position)) (PreH15 : ((tail - head ) <= capacity)) (PreH16 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH18 : (found = 0)) (PreH19 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  “ ((tail - head ) = capacity) ”
  &&  “ (found = 0) ”
  &&  “ (scan >= tail) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position) ”
  &&  “ (position < n) ”
  &&  “ (word = ((@Znth Z) (position) (article) (0))) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= scan) ”
  &&  “ (scan <= tail) ”
  &&  “ (tail <= position) ”
  &&  “ ((tail - head ) <= capacity) ”
  &&  “ (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article))))) ”
  &&  “ (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article))))) ”
  &&  “ (found = 0) ”
  &&  “ ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )) ”
  &&  (((history + (tail * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg history (tail + 1 ) n )
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
.

Definition machine_translation_partial_solve_wit_5 :=
forall (article: (@list Z)) (words: Z) (n: Z) (capacity: Z) (history: Z) (inserted: (@list Z)) (position: Z) (word: Z) (head: Z) (scan: Z) (tail: Z) (found: Z)  (PreH1 : ((tail - head ) <> capacity)) (PreH2 : (found = 0)) (PreH3 : (scan >= tail)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 100)) (PreH8 : (0 <= position)) (PreH9 : (position < n)) (PreH10 : (word = ((@Znth Z) (position) (article) (0)))) (PreH11 : (0 <= head)) (PreH12 : (head <= scan)) (PreH13 : (scan <= tail)) (PreH14 : (tail <= position)) (PreH15 : ((tail - head ) <= capacity)) (PreH16 : (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH17 : (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article)))))) (PreH18 : (found = 0)) (PreH19 : ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) ))),
  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
  **  (IntArray.undef_seg history tail n )
|--
  “ ((tail - head ) <> capacity) ”
  &&  “ (found = 0) ”
  &&  “ (scan >= tail) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= position) ”
  &&  “ (position < n) ”
  &&  “ (word = ((@Znth Z) (position) (article) (0))) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= scan) ”
  &&  “ (scan <= tail) ”
  &&  “ (tail <= position) ”
  &&  “ ((tail - head ) <= capacity) ”
  &&  “ (((@sublist Z) (head) (tail) (inserted)) = (FIFOCache (capacity) (((@sublist Z) (0) (position) (article))))) ”
  &&  “ (tail = (FIFOLookups (capacity) (((@sublist Z) (0) (position) (article))))) ”
  &&  “ (found = 0) ”
  &&  “ ~(((@In Z) word ((@sublist Z) (head) (scan) (inserted)) )) ”
  &&  (((history + (tail * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg history (tail + 1 ) n )
  **  (IntArray.full words n article )
  **  (IntArray.seg history 0 tail inserted )
.

Module Type VC_Correct.


Axiom proof_of_machine_translation_safety_wit_1 : machine_translation_safety_wit_1.
Axiom proof_of_machine_translation_safety_wit_2 : machine_translation_safety_wit_2.
Axiom proof_of_machine_translation_safety_wit_3 : machine_translation_safety_wit_3.
Axiom proof_of_machine_translation_safety_wit_4 : machine_translation_safety_wit_4.
Axiom proof_of_machine_translation_safety_wit_5 : machine_translation_safety_wit_5.
Axiom proof_of_machine_translation_safety_wit_6 : machine_translation_safety_wit_6.
Axiom proof_of_machine_translation_safety_wit_7 : machine_translation_safety_wit_7.
Axiom proof_of_machine_translation_safety_wit_8 : machine_translation_safety_wit_8.
Axiom proof_of_machine_translation_safety_wit_9 : machine_translation_safety_wit_9.
Axiom proof_of_machine_translation_safety_wit_10 : machine_translation_safety_wit_10.
Axiom proof_of_machine_translation_safety_wit_11 : machine_translation_safety_wit_11.
Axiom proof_of_machine_translation_safety_wit_12 : machine_translation_safety_wit_12.
Axiom proof_of_machine_translation_safety_wit_13 : machine_translation_safety_wit_13.
Axiom proof_of_machine_translation_safety_wit_14 : machine_translation_safety_wit_14.
Axiom proof_of_machine_translation_safety_wit_15 : machine_translation_safety_wit_15.
Axiom proof_of_machine_translation_safety_wit_16 : machine_translation_safety_wit_16.
Axiom proof_of_machine_translation_safety_wit_17 : machine_translation_safety_wit_17.
Axiom proof_of_machine_translation_safety_wit_18 : machine_translation_safety_wit_18.
Axiom proof_of_machine_translation_safety_wit_19 : machine_translation_safety_wit_19.
Axiom proof_of_machine_translation_safety_wit_20 : machine_translation_safety_wit_20.
Axiom proof_of_machine_translation_safety_wit_21 : machine_translation_safety_wit_21.
Axiom proof_of_machine_translation_safety_wit_22 : machine_translation_safety_wit_22.
Axiom proof_of_machine_translation_safety_wit_23 : machine_translation_safety_wit_23.
Axiom proof_of_machine_translation_safety_wit_24 : machine_translation_safety_wit_24.
Axiom proof_of_machine_translation_safety_wit_25 : machine_translation_safety_wit_25.
Axiom proof_of_machine_translation_safety_wit_26 : machine_translation_safety_wit_26.
Axiom proof_of_machine_translation_safety_wit_27 : machine_translation_safety_wit_27.
Axiom proof_of_machine_translation_safety_wit_28 : machine_translation_safety_wit_28.
Axiom proof_of_machine_translation_safety_wit_29 : machine_translation_safety_wit_29.
Axiom proof_of_machine_translation_safety_wit_30 : machine_translation_safety_wit_30.
Axiom proof_of_machine_translation_safety_wit_31 : machine_translation_safety_wit_31.
Axiom proof_of_machine_translation_entail_wit_1 : machine_translation_entail_wit_1.
Axiom proof_of_machine_translation_entail_wit_2 : machine_translation_entail_wit_2.
Axiom proof_of_machine_translation_entail_wit_3_1 : machine_translation_entail_wit_3_1.
Axiom proof_of_machine_translation_entail_wit_3_2 : machine_translation_entail_wit_3_2.
Axiom proof_of_machine_translation_entail_wit_3_3 : machine_translation_entail_wit_3_3.
Axiom proof_of_machine_translation_entail_wit_3_4 : machine_translation_entail_wit_3_4.
Axiom proof_of_machine_translation_entail_wit_4_1 : machine_translation_entail_wit_4_1.
Axiom proof_of_machine_translation_entail_wit_4_2 : machine_translation_entail_wit_4_2.
Axiom proof_of_machine_translation_entail_wit_4_3 : machine_translation_entail_wit_4_3.
Axiom proof_of_machine_translation_return_wit_1 : machine_translation_return_wit_1.
Axiom proof_of_machine_translation_partial_solve_wit_1 : machine_translation_partial_solve_wit_1.
Axiom proof_of_machine_translation_partial_solve_wit_2 : machine_translation_partial_solve_wit_2.
Axiom proof_of_machine_translation_partial_solve_wit_3 : machine_translation_partial_solve_wit_3.
Axiom proof_of_machine_translation_partial_solve_wit_4 : machine_translation_partial_solve_wit_4.
Axiom proof_of_machine_translation_partial_solve_wit_5 : machine_translation_partial_solve_wit_5.

End VC_Correct.
