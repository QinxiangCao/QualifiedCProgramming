From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_lib.
Local Open Scope sac.

Module Specs.
Module maxSlidingWindow.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as nums), ((_ as n), ((_ as k), (_ as out)))) =>
  (“ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )))
  (fun '((_ as nums), ((_ as n), ((_ as k), (_ as out)))) (_ : unit) =>
  (EX (out_l: (@list Z)) ,
  “ (SlidingWindowMaximum l k out_l ) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.full out ((n - k ) + 1 ) out_l )))
  F.
End maxSlidingWindow.
End Specs.

Module FnPtrSpec.
Module maxSlidingWindow.
Definition default : Assertion :=
  func_ptr_spec ( &( "maxSlidingWindow" ) ) Specs.maxSlidingWindow.default.
End maxSlidingWindow.
End FnPtrSpec.

(*----- Function maxSlidingWindow -----*)

Definition maxSlidingWindow_safety_wit_1 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "z" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "q" ) ) 100000 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxSlidingWindow_safety_wit_2 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )
  **  (IntArray.seg ( &( "q" ) ) 0 z q_init )
  **  (IntArray.undef_seg ( &( "q" ) ) z n )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxSlidingWindow_safety_wit_3 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  (IntArray.seg ( &( "q" ) ) 0 (z + 1 ) ((@app Z) (q_init) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "q" ) ) (z + 1 ) n )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ ((z + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (z + 1 )) ”
.

Definition maxSlidingWindow_safety_wit_4 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  (IntArray.seg ( &( "q" ) ) 0 (z + 1 ) ((@app Z) (q_init) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "q" ) ) (z + 1 ) n )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxSlidingWindow_safety_wit_5 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  ((( &( "head" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )
  **  (IntArray.seg ( &( "q" ) ) 0 z q_init )
  **  (IntArray.undef_seg ( &( "q" ) ) z n )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxSlidingWindow_safety_wit_6 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  ((( &( "tail" ) )) # Int  |->_)
  **  ((( &( "head" ) )) # Int  |-> 0)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )
  **  (IntArray.seg ( &( "q" ) ) 0 z q_init )
  **  (IntArray.undef_seg ( &( "q" ) ) z n )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxSlidingWindow_safety_wit_7 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  ((( &( "out_idx" ) )) # Int  |->_)
  **  ((( &( "tail" ) )) # Int  |-> 0)
  **  ((( &( "head" ) )) # Int  |-> 0)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )
  **  (IntArray.seg ( &( "q" ) ) 0 z q_init )
  **  (IntArray.undef_seg ( &( "q" ) ) z n )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxSlidingWindow_safety_wit_8 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_idx" ) )) # Int  |-> 0)
  **  ((( &( "tail" ) )) # Int  |-> 0)
  **  ((( &( "head" ) )) # Int  |-> 0)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )
  **  (IntArray.seg ( &( "q" ) ) 0 z q_init )
  **  (IntArray.undef_seg ( &( "q" ) ) z n )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxSlidingWindow_safety_wit_9 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head < tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (IntArray.full ( &( "q" ) ) n q_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ ((i - k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - k )) ”
.

Definition maxSlidingWindow_safety_wit_10 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth head q_l 0) <= (i - k ))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (IntArray.full ( &( "q" ) ) n q_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ ((head + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (head + 1 )) ”
.

Definition maxSlidingWindow_safety_wit_11 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth head q_l 0) <= (i - k ))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (IntArray.full ( &( "q" ) ) n q_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxSlidingWindow_safety_wit_12 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head < tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueuePendingState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ ((tail - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tail - 1 )) ”
.

Definition maxSlidingWindow_safety_wit_13 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head < tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueuePendingState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxSlidingWindow_safety_wit_14 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) <= (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (IntArray.full nums n l )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ ((tail - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tail - 1 )) ”
.

Definition maxSlidingWindow_safety_wit_15 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) <= (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (IntArray.full nums n l )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxSlidingWindow_safety_wit_16 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueuePendingState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (IntArray.full ( &( "q" ) ) n ((@replace_Znth Z) (tail) (i) (q_l)) )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ ((tail + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tail + 1 )) ”
.

Definition maxSlidingWindow_safety_wit_17 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueuePendingState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (IntArray.full ( &( "q" ) ) n ((@replace_Znth Z) (tail) (i) (q_l)) )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxSlidingWindow_safety_wit_18 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) > (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (IntArray.full ( &( "q" ) ) n ((@replace_Znth Z) (tail) (i) (q_l)) )
  **  (IntArray.full nums n l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ ((tail + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tail + 1 )) ”
.

Definition maxSlidingWindow_safety_wit_19 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) > (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (IntArray.full ( &( "q" ) ) n ((@replace_Znth Z) (tail) (i) (q_l)) )
  **  (IntArray.full nums n l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxSlidingWindow_safety_wit_20 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (q_l)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1 ))) (PreH11 : (0 <= out_idx)) (PreH12 : (out_idx <= ((n - k ) + 1 ))) (PreH13 : ((i < k) -> (out_idx = 0))) (PreH14 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH15 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )) (PreH17 : (((@Zlength Z) (out_l)) = out_idx)) (PreH18 : (SWMOutputPrefix l k out_idx out_l )) (PreH19 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH20 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH21 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition maxSlidingWindow_safety_wit_21 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (q_l)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1 ))) (PreH11 : (0 <= out_idx)) (PreH12 : (out_idx <= ((n - k ) + 1 ))) (PreH13 : ((i < k) -> (out_idx = 0))) (PreH14 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH15 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )) (PreH17 : (((@Zlength Z) (out_l)) = out_idx)) (PreH18 : (SWMOutputPrefix l k out_idx out_l )) (PreH19 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH20 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH21 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxSlidingWindow_safety_wit_22 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (q_l)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1 ))) (PreH11 : (head < n)) (PreH12 : (0 <= (Znth head q_l 0))) (PreH13 : ((Znth head q_l 0) < n)) (PreH14 : (out_idx = ((i - k ) + 1 ))) (PreH15 : (0 <= out_idx)) (PreH16 : (out_idx < ((n - k ) + 1 ))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : (WindowMaxValue l ((i - k ) + 1 ) (i + 1 ) (Znth (Znth head q_l 0) l 0) )),
  (IntArray.seg out 0 (out_idx + 1 ) ((@app Z) (out_l) (((@cons Z) ((Znth (Znth head q_l 0) l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out (out_idx + 1 ) ((n - k ) + 1 ) )
  **  (IntArray.full nums n l )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ ((out_idx + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (out_idx + 1 )) ”
.

Definition maxSlidingWindow_safety_wit_23 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (q_l)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1 ))) (PreH11 : (head < n)) (PreH12 : (0 <= (Znth head q_l 0))) (PreH13 : ((Znth head q_l 0) < n)) (PreH14 : (out_idx = ((i - k ) + 1 ))) (PreH15 : (0 <= out_idx)) (PreH16 : (out_idx < ((n - k ) + 1 ))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : (WindowMaxValue l ((i - k ) + 1 ) (i + 1 ) (Znth (Znth head q_l 0) l 0) )),
  (IntArray.seg out 0 (out_idx + 1 ) ((@app Z) (out_l) (((@cons Z) ((Znth (Znth head q_l 0) l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out (out_idx + 1 ) ((n - k ) + 1 ) )
  **  (IntArray.full nums n l )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxSlidingWindow_safety_wit_24 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (q_l)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= head)) (PreH9 : (head <= tail)) (PreH10 : (tail <= (i + 1 ))) (PreH11 : (0 <= out_idx)) (PreH12 : (out_idx <= ((n - k ) + 1 ))) (PreH13 : (((i + 1 ) < k) -> (out_idx = 0))) (PreH14 : ((k <= (i + 1 )) -> (out_idx = (((i + 1 ) - k ) + 1 )))) (PreH15 : ((k <= (i + 1 )) -> (head < tail))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition maxSlidingWindow_safety_wit_25 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (q_l)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= head)) (PreH9 : (head <= tail)) (PreH10 : (tail <= (i + 1 ))) (PreH11 : (0 <= out_idx)) (PreH12 : (out_idx <= ((n - k ) + 1 ))) (PreH13 : (((i + 1 ) < k) -> (out_idx = 0))) (PreH14 : ((k <= (i + 1 )) -> (out_idx = (((i + 1 ) - k ) + 1 )))) (PreH15 : ((k <= (i + 1 )) -> (head < tail))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "out_idx" ) )) # Int  |-> out_idx)
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxSlidingWindow_entail_wit_1 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "q" ) ) 100000 )
  **  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )
|--
  EX (q_init: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (q_init)) = 0) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )
  **  (IntArray.seg ( &( "q" ) ) 0 0 q_init )
  **  (IntArray.undef_seg ( &( "q" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "q" ) ) 100000 )
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  (IntArray.undef_seg ( &( "q" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
).

Definition maxSlidingWindow_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "q" ) ) 100000 )
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
.

Definition maxSlidingWindow_entail_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (n: Z) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "q" ) ) 100000 )
|--
  (IntArray.undef_seg ( &( "q" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
.

Definition maxSlidingWindow_entail_wit_2 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  (IntArray.seg ( &( "q" ) ) 0 (z + 1 ) ((@app Z) (q_init) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "q" ) ) (z + 1 ) n )
  **  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  EX (q_init_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (0 <= (z + 1 )) ”
  &&  “ ((z + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (q_init_2)) = (z + 1 )) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )
  **  (IntArray.seg ( &( "q" ) ) 0 (z + 1 ) q_init_2 )
  **  (IntArray.undef_seg ( &( "q" ) ) (z + 1 ) n )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  TT && emp 
|--
  “ (((@Zlength Z) (((@app Z) (q_init) (((@cons Z) (0) ((@nil Z))))))) = (z + 1 )) ”
  &&  emp
).

Definition maxSlidingWindow_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  (((@Zlength Z) (((@app Z) (q_init) (((@cons Z) (0) ((@nil Z))))))) = (z + 1 ))
.

Definition maxSlidingWindow_entail_wit_3 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )
  **  (IntArray.seg ( &( "q" ) ) 0 z q_init )
  **  (IntArray.undef_seg ( &( "q" ) ) z n )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  EX (out_l: (@list Z))  (q_l: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((n - k ) + 1 )) ”
  &&  “ ((0 < k) -> (0 = 0)) ”
  &&  “ ((k <= 0) -> (0 = ((0 - k ) + 1 ))) ”
  &&  “ ((k <= 0) -> (0 < 0)) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l)) = 0) ”
  &&  “ (SWMOutputPrefix l k 0 out_l ) ”
  &&  “ (SWMQueueState l q_l 0 0 0 k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (q_l)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (0) (0) (q_l)) ) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.seg out 0 0 out_l )
  **  (IntArray.undef_seg out 0 ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  TT && emp 
|--
  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (0) (0) (q_init)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (q_init)) ) ”
  &&  “ (SWMQueueState l q_init 0 0 0 k ) ”
  &&  “ (SWMOutputPrefix l k 0 (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition maxSlidingWindow_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  ((@Forall Z) (Z.gt (n)) ((@sublist Z) (0) (0) (q_init)) )
.

Definition maxSlidingWindow_entail_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (k: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (q_init)) )
.

Definition maxSlidingWindow_entail_wit_3_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (k: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  (SWMQueueState l q_init 0 0 0 k )
.

Definition maxSlidingWindow_entail_wit_3_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (k: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  (SWMOutputPrefix l k 0 (@nil Z) )
.

Definition maxSlidingWindow_entail_wit_3_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (k: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition maxSlidingWindow_entail_wit_4 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((k <= i) -> (head < tail))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  EX (out_l_2: (@list Z))  (q_l_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l_2)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= i) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx <= ((n - k ) + 1 )) ”
  &&  “ ((i < k) -> (out_idx = 0)) ”
  &&  “ ((k <= i) -> (out_idx = ((i - k ) + 1 ))) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l_2)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l_2 ) ”
  &&  “ (SWMQueueDropLoopState l q_l_2 head tail i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l_2)) ) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l_2 )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l_2 )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((k <= i) -> (head < tail))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  TT && emp 
|--
  “ (SWMQueueDropLoopState l q_l head tail i k ) ”
  &&  emp
).

Definition maxSlidingWindow_entail_wit_4_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((k <= i) -> (head < tail))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (SWMQueueDropLoopState l q_l head tail i k )
.

Definition maxSlidingWindow_entail_wit_5 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth head q_l 0) <= (i - k ))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  EX (out_l_2: (@list Z))  (q_l_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l_2)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (head + 1 )) ”
  &&  “ ((head + 1 ) <= tail) ”
  &&  “ (tail <= i) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx <= ((n - k ) + 1 )) ”
  &&  “ ((i < k) -> (out_idx = 0)) ”
  &&  “ ((k <= i) -> (out_idx = ((i - k ) + 1 ))) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l_2)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l_2 ) ”
  &&  “ (SWMQueueDropLoopState l q_l_2 (head + 1 ) tail i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) ((head + 1 )) (tail) (q_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) ((head + 1 )) (tail) (q_l_2)) ) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l_2 )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l_2 )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth head q_l 0) <= (i - k ))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) ((head + 1 )) (tail) (q_l)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) ((head + 1 )) (tail) (q_l)) ) ”
  &&  “ (SWMQueueDropLoopState l q_l (head + 1 ) tail i k ) ”
  &&  emp
).

Definition maxSlidingWindow_entail_wit_5_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth head q_l 0) <= (i - k ))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  ((@Forall Z) (Z.gt (n)) ((@sublist Z) ((head + 1 )) (tail) (q_l)) )
.

Definition maxSlidingWindow_entail_wit_5_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth head q_l 0) <= (i - k ))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) ((head + 1 )) (tail) (q_l)) )
.

Definition maxSlidingWindow_entail_wit_5_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth head q_l 0) <= (i - k ))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (SWMQueueDropLoopState l q_l (head + 1 ) tail i k )
.

Definition maxSlidingWindow_entail_wit_6_1 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  EX (out_l_2: (@list Z))  (q_l_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l_2)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= i) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx <= ((n - k ) + 1 )) ”
  &&  “ ((i < k) -> (out_idx = 0)) ”
  &&  “ ((k <= i) -> (out_idx = ((i - k ) + 1 ))) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l_2)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l_2 ) ”
  &&  “ (SWMQueuePendingState l q_l_2 head tail i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l_2)) ) ”
  &&  “ ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l_2 0))) /\ ((Znth (tail - 1 ) q_l_2 0) < n))) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l_2 )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l_2 )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  TT && emp 
|--
  “ (SWMQueuePendingState l q_l head tail i k ) ”
  &&  emp
).

Definition maxSlidingWindow_entail_wit_6_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (SWMQueuePendingState l q_l head tail i k )
.

Definition maxSlidingWindow_entail_wit_6_2 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth head q_l 0) > (i - k ))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  EX (out_l_2: (@list Z))  (q_l_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l_2)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= i) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx <= ((n - k ) + 1 )) ”
  &&  “ ((i < k) -> (out_idx = 0)) ”
  &&  “ ((k <= i) -> (out_idx = ((i - k ) + 1 ))) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l_2)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l_2 ) ”
  &&  “ (SWMQueuePendingState l q_l_2 head tail i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l_2)) ) ”
  &&  “ ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l_2 0))) /\ ((Znth (tail - 1 ) q_l_2 0) < n))) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l_2 )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l_2 )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth head q_l 0) > (i - k ))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  TT && emp 
|--
  “ ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n))) ”
  &&  “ (SWMQueuePendingState l q_l head tail i k ) ”
  &&  emp
).

Definition maxSlidingWindow_entail_wit_6_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth head q_l 0) > (i - k ))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))
.

Definition maxSlidingWindow_entail_wit_6_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth head q_l 0) > (i - k ))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (SWMQueuePendingState l q_l head tail i k )
.

Definition maxSlidingWindow_entail_wit_7 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) <= (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (IntArray.full nums n l )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  EX (out_l_2: (@list Z))  (q_l_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l_2)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= (tail - 1 )) ”
  &&  “ ((tail - 1 ) <= i) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx <= ((n - k ) + 1 )) ”
  &&  “ ((i < k) -> (out_idx = 0)) ”
  &&  “ ((k <= i) -> (out_idx = ((i - k ) + 1 ))) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l_2)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l_2 ) ”
  &&  “ (SWMQueuePendingState l q_l_2 head (tail - 1 ) i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) ((tail - 1 )) (q_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) ((tail - 1 )) (q_l_2)) ) ”
  &&  “ ((head < (tail - 1 )) -> ((((0 <= ((tail - 1 ) - 1 )) /\ (((tail - 1 ) - 1 ) < n)) /\ (0 <= (Znth ((tail - 1 ) - 1 ) q_l_2 0))) /\ ((Znth ((tail - 1 ) - 1 ) q_l_2 0) < n))) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l_2 )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l_2 )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) <= (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  TT && emp 
|--
  “ ((head < (tail - 1 )) -> ((((0 <= ((tail - 1 ) - 1 )) /\ (((tail - 1 ) - 1 ) < n)) /\ (0 <= (Znth ((tail - 1 ) - 1 ) q_l 0))) /\ ((Znth ((tail - 1 ) - 1 ) q_l 0) < n))) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) ((tail - 1 )) (q_l)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) ((tail - 1 )) (q_l)) ) ”
  &&  “ (SWMQueuePendingState l q_l head (tail - 1 ) i k ) ”
  &&  emp
).

Definition maxSlidingWindow_entail_wit_7_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) <= (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  ((head < (tail - 1 )) -> ((((0 <= ((tail - 1 ) - 1 )) /\ (((tail - 1 ) - 1 ) < n)) /\ (0 <= (Znth ((tail - 1 ) - 1 ) q_l 0))) /\ ((Znth ((tail - 1 ) - 1 ) q_l 0) < n)))
.

Definition maxSlidingWindow_entail_wit_7_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) <= (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) ((tail - 1 )) (q_l)) )
.

Definition maxSlidingWindow_entail_wit_7_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) <= (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) ((tail - 1 )) (q_l)) )
.

Definition maxSlidingWindow_entail_wit_7_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) <= (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (SWMQueuePendingState l q_l head (tail - 1 ) i k )
.

Definition maxSlidingWindow_entail_wit_8_1 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueuePendingState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (IntArray.full ( &( "q" ) ) n ((@replace_Znth Z) (tail) (i) (q_l)) )
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  EX (out_l_2: (@list Z))  (q_l_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l_2)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head < (tail + 1 )) ”
  &&  “ ((tail + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx <= ((n - k ) + 1 )) ”
  &&  “ ((i < k) -> (out_idx = 0)) ”
  &&  “ ((k <= i) -> (out_idx = ((i - k ) + 1 ))) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l_2)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l_2 ) ”
  &&  “ (SWMQueueState l q_l_2 head (tail + 1 ) (i + 1 ) k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) ((tail + 1 )) (q_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) ((tail + 1 )) (q_l_2)) ) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l_2 )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l_2 )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueuePendingState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  TT && emp 
|--
  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) ((tail + 1 )) (((@replace_Znth Z) (tail) (i) (q_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) ((tail + 1 )) (((@replace_Znth Z) (tail) (i) (q_l)))) ) ”
  &&  “ (SWMQueueState l ((@replace_Znth Z) (tail) (i) (q_l)) head (tail + 1 ) (i + 1 ) k ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (tail) (i) (q_l)))) = n) ”
  &&  emp
).

Definition maxSlidingWindow_entail_wit_8_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueuePendingState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) ((tail + 1 )) (((@replace_Znth Z) (tail) (i) (q_l)))) )
.

Definition maxSlidingWindow_entail_wit_8_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueuePendingState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) ((tail + 1 )) (((@replace_Znth Z) (tail) (i) (q_l)))) )
.

Definition maxSlidingWindow_entail_wit_8_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueuePendingState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (SWMQueueState l ((@replace_Znth Z) (tail) (i) (q_l)) head (tail + 1 ) (i + 1 ) k )
.

Definition maxSlidingWindow_entail_wit_8_1_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueuePendingState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (((@Zlength Z) (((@replace_Znth Z) (tail) (i) (q_l)))) = n)
.

Definition maxSlidingWindow_entail_wit_8_2 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) > (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (IntArray.full ( &( "q" ) ) n ((@replace_Znth Z) (tail) (i) (q_l)) )
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  EX (out_l_2: (@list Z))  (q_l_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l_2)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head < (tail + 1 )) ”
  &&  “ ((tail + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx <= ((n - k ) + 1 )) ”
  &&  “ ((i < k) -> (out_idx = 0)) ”
  &&  “ ((k <= i) -> (out_idx = ((i - k ) + 1 ))) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l_2)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l_2 ) ”
  &&  “ (SWMQueueState l q_l_2 head (tail + 1 ) (i + 1 ) k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) ((tail + 1 )) (q_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) ((tail + 1 )) (q_l_2)) ) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l_2 )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l_2 )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) > (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  TT && emp 
|--
  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) ((tail + 1 )) (((@replace_Znth Z) (tail) (i) (q_l)))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) ((tail + 1 )) (((@replace_Znth Z) (tail) (i) (q_l)))) ) ”
  &&  “ (SWMQueueState l ((@replace_Znth Z) (tail) (i) (q_l)) head (tail + 1 ) (i + 1 ) k ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (tail) (i) (q_l)))) = n) ”
  &&  emp
).

Definition maxSlidingWindow_entail_wit_8_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) > (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) ((tail + 1 )) (((@replace_Znth Z) (tail) (i) (q_l)))) )
.

Definition maxSlidingWindow_entail_wit_8_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) > (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) ((tail + 1 )) (((@replace_Znth Z) (tail) (i) (q_l)))) )
.

Definition maxSlidingWindow_entail_wit_8_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) > (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (SWMQueueState l ((@replace_Znth Z) (tail) (i) (q_l)) head (tail + 1 ) (i + 1 ) k )
.

Definition maxSlidingWindow_entail_wit_8_2_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) > (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (((@Zlength Z) (((@replace_Znth Z) (tail) (i) (q_l)))) = n)
.

Definition maxSlidingWindow_entail_wit_9 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (i >= (k - 1 ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head < tail)) (PreH11 : (tail <= (i + 1 ))) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  EX (out_l_2: (@list Z))  (q_l_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l_2)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head < tail) ”
  &&  “ (tail <= (i + 1 )) ”
  &&  “ (head < n) ”
  &&  “ (0 <= (Znth head q_l_2 0)) ”
  &&  “ ((Znth head q_l_2 0) < n) ”
  &&  “ (out_idx = ((i - k ) + 1 )) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx < ((n - k ) + 1 )) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l_2)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l_2 ) ”
  &&  “ (SWMQueueState l q_l_2 head tail (i + 1 ) k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l_2)) ) ”
  &&  “ (WindowMaxValue l ((i - k ) + 1 ) (i + 1 ) (Znth (Znth head q_l_2 0) l 0) ) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l_2 )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l_2 )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (i >= (k - 1 ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head < tail)) (PreH11 : (tail <= (i + 1 ))) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  TT && emp 
|--
  “ (WindowMaxValue l ((i - k ) + 1 ) (i + 1 ) (Znth (Znth head q_l 0) l 0) ) ”
  &&  “ ((Znth head q_l 0) < n) ”
  &&  “ (0 <= (Znth head q_l 0)) ”
  &&  emp
).

Definition maxSlidingWindow_entail_wit_9_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (i >= (k - 1 ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head < tail)) (PreH11 : (tail <= (i + 1 ))) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (WindowMaxValue l ((i - k ) + 1 ) (i + 1 ) (Znth (Znth head q_l 0) l 0) )
.

Definition maxSlidingWindow_entail_wit_9_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (i >= (k - 1 ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head < tail)) (PreH11 : (tail <= (i + 1 ))) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  ((Znth head q_l 0) < n)
.

Definition maxSlidingWindow_entail_wit_9_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (i >= (k - 1 ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head < tail)) (PreH11 : (tail <= (i + 1 ))) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (0 <= (Znth head q_l 0))
.

Definition maxSlidingWindow_entail_wit_10_1 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (q_l)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1 ))) (PreH11 : (head < n)) (PreH12 : (0 <= (Znth head q_l 0))) (PreH13 : ((Znth head q_l 0) < n)) (PreH14 : (out_idx = ((i - k ) + 1 ))) (PreH15 : (0 <= out_idx)) (PreH16 : (out_idx < ((n - k ) + 1 ))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : (WindowMaxValue l ((i - k ) + 1 ) (i + 1 ) (Znth (Znth head q_l 0) l 0) )),
  (IntArray.seg out 0 (out_idx + 1 ) ((@app Z) (out_l) (((@cons Z) ((Znth (Znth head q_l 0) l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out (out_idx + 1 ) ((n - k ) + 1 ) )
  **  (IntArray.full nums n l )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  EX (out_l_2: (@list Z))  (q_l_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l_2)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= (i + 1 )) ”
  &&  “ (0 <= (out_idx + 1 )) ”
  &&  “ ((out_idx + 1 ) <= ((n - k ) + 1 )) ”
  &&  “ (((i + 1 ) < k) -> ((out_idx + 1 ) = 0)) ”
  &&  “ ((k <= (i + 1 )) -> ((out_idx + 1 ) = (((i + 1 ) - k ) + 1 ))) ”
  &&  “ ((k <= (i + 1 )) -> (head < tail)) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l_2)) = (out_idx + 1 )) ”
  &&  “ (SWMOutputPrefix l k (out_idx + 1 ) out_l_2 ) ”
  &&  “ (SWMQueueState l q_l_2 head tail (i + 1 ) k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l_2)) ) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.seg out 0 (out_idx + 1 ) out_l_2 )
  **  (IntArray.undef_seg out (out_idx + 1 ) ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l_2 )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (q_l)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1 ))) (PreH11 : (head < n)) (PreH12 : (0 <= (Znth head q_l 0))) (PreH13 : ((Znth head q_l 0) < n)) (PreH14 : (out_idx = ((i - k ) + 1 ))) (PreH15 : (0 <= out_idx)) (PreH16 : (out_idx < ((n - k ) + 1 ))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : (WindowMaxValue l ((i - k ) + 1 ) (i + 1 ) (Znth (Znth head q_l 0) l 0) )),
  TT && emp 
|--
  “ (SWMOutputPrefix l k (((i - k ) + 1 ) + 1 ) ((@app Z) (out_l) (((@cons Z) ((Znth (Znth head q_l 0) l 0)) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (out_l) (((@cons Z) ((Znth (Znth head q_l 0) l 0)) ((@nil Z))))))) = (((i - k ) + 1 ) + 1 )) ”
  &&  emp
).

Definition maxSlidingWindow_entail_wit_10_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (q_l)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1 ))) (PreH11 : (head < n)) (PreH12 : (0 <= (Znth head q_l 0))) (PreH13 : ((Znth head q_l 0) < n)) (PreH14 : (out_idx = ((i - k ) + 1 ))) (PreH15 : (0 <= out_idx)) (PreH16 : (out_idx < ((n - k ) + 1 ))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : (WindowMaxValue l ((i - k ) + 1 ) (i + 1 ) (Znth (Znth head q_l 0) l 0) )),
  (SWMOutputPrefix l k (((i - k ) + 1 ) + 1 ) ((@app Z) (out_l) (((@cons Z) ((Znth (Znth head q_l 0) l 0)) ((@nil Z))))) )
.

Definition maxSlidingWindow_entail_wit_10_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (q_l)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1 ))) (PreH11 : (head < n)) (PreH12 : (0 <= (Znth head q_l 0))) (PreH13 : ((Znth head q_l 0) < n)) (PreH14 : (out_idx = ((i - k ) + 1 ))) (PreH15 : (0 <= out_idx)) (PreH16 : (out_idx < ((n - k ) + 1 ))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : (WindowMaxValue l ((i - k ) + 1 ) (i + 1 ) (Znth (Znth head q_l 0) l 0) )),
  (((@Zlength Z) (((@app Z) (out_l) (((@cons Z) ((Znth (Znth head q_l 0) l 0)) ((@nil Z))))))) = (((i - k ) + 1 ) + 1 ))
.

Definition maxSlidingWindow_entail_wit_10_2 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (i < (k - 1 ))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head < tail)) (PreH11 : (tail <= (i + 1 ))) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  EX (out_l_2: (@list Z))  (q_l_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l_2)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= (i + 1 )) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx <= ((n - k ) + 1 )) ”
  &&  “ (((i + 1 ) < k) -> (out_idx = 0)) ”
  &&  “ ((k <= (i + 1 )) -> (out_idx = (((i + 1 ) - k ) + 1 ))) ”
  &&  “ ((k <= (i + 1 )) -> (head < tail)) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l_2)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l_2 ) ”
  &&  “ (SWMQueueState l q_l_2 head tail (i + 1 ) k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l_2)) ) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l_2 )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l_2 )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
.

Definition maxSlidingWindow_entail_wit_11 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (q_l)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= head)) (PreH9 : (head <= tail)) (PreH10 : (tail <= (i + 1 ))) (PreH11 : (0 <= out_idx)) (PreH12 : (out_idx <= ((n - k ) + 1 ))) (PreH13 : (((i + 1 ) < k) -> (out_idx = 0))) (PreH14 : ((k <= (i + 1 )) -> (out_idx = (((i + 1 ) - k ) + 1 )))) (PreH15 : ((k <= (i + 1 )) -> (head < tail))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  EX (out_l_2: (@list Z))  (q_l_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l_2)) = n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= (i + 1 )) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx <= ((n - k ) + 1 )) ”
  &&  “ (((i + 1 ) < k) -> (out_idx = 0)) ”
  &&  “ ((k <= (i + 1 )) -> (out_idx = (((i + 1 ) - k ) + 1 ))) ”
  &&  “ ((k <= (i + 1 )) -> (head < tail)) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l_2)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l_2 ) ”
  &&  “ (SWMQueueState l q_l_2 head tail (i + 1 ) k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l_2)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l_2)) ) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l_2 )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l_2 )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
.

Definition maxSlidingWindow_entail_wit_12 :=
(
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((k <= i) -> (head < tail))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  EX (out_l_2: (@list Z)) ,
  “ (0 <= head) ”
  &&  “ (0 <= tail) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (SlidingWindowMaximum l k out_l_2 ) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.full out ((n - k ) + 1 ) out_l_2 )
  **  (IntArray.undef_full ( &( "q" ) ) 100000 )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((k <= i) -> (head < tail))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (SlidingWindowMaximum l k out_l ) ”
  &&  (IntArray.undef_full ( &( "q" ) ) 100000 )
).

Definition maxSlidingWindow_entail_wit_12_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((k <= i) -> (head < tail))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (SlidingWindowMaximum l k out_l ) ”
.

Definition maxSlidingWindow_entail_wit_12_split_goal_spatial :=
forall (l: (@list Z)) (n: Z) (k: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((k <= i) -> (head < tail))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  (IntArray.undef_full ( &( "q" ) ) 100000 )
.

Definition maxSlidingWindow_return_wit_1 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (0 <= head)) (PreH2 : (0 <= tail)) (PreH3 : (0 <= out_idx)) (PreH4 : (SlidingWindowMaximum l k out_l )),
  (IntArray.full nums n l )
  **  (IntArray.full out ((n - k ) + 1 ) out_l )
|--
  EX (out_l_2: (@list Z)) ,
  “ (SlidingWindowMaximum l k out_l_2 ) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.full out ((n - k ) + 1 ) out_l_2 )
.

Definition maxSlidingWindow_partial_solve_wit_1 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (q_init: (@list Z)) (z: Z)  (PreH1 : (z < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (q_init)) = z)),
  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )
  **  (IntArray.seg ( &( "q" ) ) 0 z q_init )
  **  (IntArray.undef_seg ( &( "q" ) ) z n )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (z < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= n) ”
  &&  “ (((@Zlength Z) (q_init)) = z) ”
  &&  (((( &( "q" ) ) + (z * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "q" ) ) (z + 1 ) n )
  **  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )
  **  (IntArray.seg ( &( "q" ) ) 0 z q_init )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
.

Definition maxSlidingWindow_partial_solve_wit_2 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head < tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueueDropLoopState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )),
  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (head < tail) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= i) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx <= ((n - k ) + 1 )) ”
  &&  “ ((i < k) -> (out_idx = 0)) ”
  &&  “ ((k <= i) -> (out_idx = ((i - k ) + 1 ))) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l ) ”
  &&  “ (SWMQueueDropLoopState l q_l head tail i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  (((( &( "q" ) ) + (head * sizeof(INT)))) # Int  |-> (Znth head q_l 0))
  **  (IntArray.missing_i ( &( "q" ) ) head 0 n q_l )
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
.

Definition maxSlidingWindow_partial_solve_wit_3 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head < tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueuePendingState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (head < tail) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= i) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx <= ((n - k ) + 1 )) ”
  &&  “ ((i < k) -> (out_idx = 0)) ”
  &&  “ ((k <= i) -> (out_idx = ((i - k ) + 1 ))) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l ) ”
  &&  “ (SWMQueuePendingState l q_l head tail i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n))) ”
  &&  (((( &( "q" ) ) + ((tail - 1 ) * sizeof(INT)))) # Int  |-> (Znth (tail - 1 ) q_l 0))
  **  (IntArray.missing_i ( &( "q" ) ) (tail - 1 ) 0 n q_l )
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
.

Definition maxSlidingWindow_partial_solve_wit_4 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head < tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueuePendingState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (head < tail) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= i) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx <= ((n - k ) + 1 )) ”
  &&  “ ((i < k) -> (out_idx = 0)) ”
  &&  “ ((k <= i) -> (out_idx = ((i - k ) + 1 ))) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l ) ”
  &&  “ (SWMQueuePendingState l q_l head tail i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n))) ”
  &&  (((nums + ((Znth (tail - 1 ) q_l 0) * sizeof(INT)))) # Int  |-> (Znth (Znth (tail - 1 ) q_l 0) l 0))
  **  (IntArray.missing_i nums (Znth (tail - 1 ) q_l 0) 0 n l )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
.

Definition maxSlidingWindow_partial_solve_wit_5 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head < tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueuePendingState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (IntArray.full nums n l )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (head < tail) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= i) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx <= ((n - k ) + 1 )) ”
  &&  “ ((i < k) -> (out_idx = 0)) ”
  &&  “ ((k <= i) -> (out_idx = ((i - k ) + 1 ))) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l ) ”
  &&  “ (SWMQueuePendingState l q_l head tail i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n))) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i nums i 0 n l )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
.

Definition maxSlidingWindow_partial_solve_wit_6 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (head >= tail)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (q_l)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= i)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx <= ((n - k ) + 1 ))) (PreH14 : ((i < k) -> (out_idx = 0))) (PreH15 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH16 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )) (PreH18 : (((@Zlength Z) (out_l)) = out_idx)) (PreH19 : (SWMOutputPrefix l k out_idx out_l )) (PreH20 : (SWMQueuePendingState l q_l head tail i k )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH22 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (head >= tail) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= i) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx <= ((n - k ) + 1 )) ”
  &&  “ ((i < k) -> (out_idx = 0)) ”
  &&  “ ((k <= i) -> (out_idx = ((i - k ) + 1 ))) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l ) ”
  &&  “ (SWMQueuePendingState l q_l head tail i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n))) ”
  &&  (((( &( "q" ) ) + (tail * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "q" ) ) tail 0 n q_l )
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
.

Definition maxSlidingWindow_partial_solve_wit_7 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : ((Znth (Znth (tail - 1 ) q_l 0) l 0) > (Znth i l 0))) (PreH2 : (head < tail)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (q_l)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= head)) (PreH11 : (head <= tail)) (PreH12 : (tail <= i)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx <= ((n - k ) + 1 ))) (PreH15 : ((i < k) -> (out_idx = 0))) (PreH16 : ((k <= i) -> (out_idx = ((i - k ) + 1 )))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueuePendingState l q_l head tail i k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n)))),
  (IntArray.full nums n l )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ ((Znth (Znth (tail - 1 ) q_l 0) l 0) > (Znth i l 0)) ”
  &&  “ (head < tail) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= i) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx <= ((n - k ) + 1 )) ”
  &&  “ ((i < k) -> (out_idx = 0)) ”
  &&  “ ((k <= i) -> (out_idx = ((i - k ) + 1 ))) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l ) ”
  &&  “ (SWMQueuePendingState l q_l head tail i k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ ((head < tail) -> ((((0 <= (tail - 1 )) /\ ((tail - 1 ) < n)) /\ (0 <= (Znth (tail - 1 ) q_l 0))) /\ ((Znth (tail - 1 ) q_l 0) < n))) ”
  &&  (((( &( "q" ) ) + (tail * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "q" ) ) tail 0 n q_l )
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
.

Definition maxSlidingWindow_partial_solve_wit_8 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (q_l)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1 ))) (PreH11 : (head < n)) (PreH12 : (0 <= (Znth head q_l 0))) (PreH13 : ((Znth head q_l 0) < n)) (PreH14 : (out_idx = ((i - k ) + 1 ))) (PreH15 : (0 <= out_idx)) (PreH16 : (out_idx < ((n - k ) + 1 ))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : (WindowMaxValue l ((i - k ) + 1 ) (i + 1 ) (Znth (Znth head q_l 0) l 0) )),
  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head < tail) ”
  &&  “ (tail <= (i + 1 )) ”
  &&  “ (head < n) ”
  &&  “ (0 <= (Znth head q_l 0)) ”
  &&  “ ((Znth head q_l 0) < n) ”
  &&  “ (out_idx = ((i - k ) + 1 )) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx < ((n - k ) + 1 )) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l ) ”
  &&  “ (SWMQueueState l q_l head tail (i + 1 ) k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ (WindowMaxValue l ((i - k ) + 1 ) (i + 1 ) (Znth (Znth head q_l 0) l 0) ) ”
  &&  (((( &( "q" ) ) + (head * sizeof(INT)))) # Int  |-> (Znth head q_l 0))
  **  (IntArray.missing_i ( &( "q" ) ) head 0 n q_l )
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
.

Definition maxSlidingWindow_partial_solve_wit_9 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (q_l)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1 ))) (PreH11 : (head < n)) (PreH12 : (0 <= (Znth head q_l 0))) (PreH13 : ((Znth head q_l 0) < n)) (PreH14 : (out_idx = ((i - k ) + 1 ))) (PreH15 : (0 <= out_idx)) (PreH16 : (out_idx < ((n - k ) + 1 ))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : (WindowMaxValue l ((i - k ) + 1 ) (i + 1 ) (Znth (Znth head q_l 0) l 0) )),
  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.full nums n l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head < tail) ”
  &&  “ (tail <= (i + 1 )) ”
  &&  “ (head < n) ”
  &&  “ (0 <= (Znth head q_l 0)) ”
  &&  “ ((Znth head q_l 0) < n) ”
  &&  “ (out_idx = ((i - k ) + 1 )) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx < ((n - k ) + 1 )) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l ) ”
  &&  “ (SWMQueueState l q_l head tail (i + 1 ) k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ (WindowMaxValue l ((i - k ) + 1 ) (i + 1 ) (Znth (Znth head q_l 0) l 0) ) ”
  &&  (((nums + ((Znth head q_l 0) * sizeof(INT)))) # Int  |-> (Znth (Znth head q_l 0) l 0))
  **  (IntArray.missing_i nums (Znth head q_l 0) 0 n l )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
.

Definition maxSlidingWindow_partial_solve_wit_10 :=
forall (l: (@list Z)) (nums: Z) (n: Z) (k: Z) (out: Z) (out_l: (@list Z)) (q_l: (@list Z)) (i: Z) (head: Z) (tail: Z) (out_idx: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (q_l)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= head)) (PreH9 : (head < tail)) (PreH10 : (tail <= (i + 1 ))) (PreH11 : (head < n)) (PreH12 : (0 <= (Znth head q_l 0))) (PreH13 : ((Znth head q_l 0) < n)) (PreH14 : (out_idx = ((i - k ) + 1 ))) (PreH15 : (0 <= out_idx)) (PreH16 : (out_idx < ((n - k ) + 1 ))) (PreH17 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )) (PreH19 : (((@Zlength Z) (out_l)) = out_idx)) (PreH20 : (SWMOutputPrefix l k out_idx out_l )) (PreH21 : (SWMQueueState l q_l head tail (i + 1 ) k )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH23 : ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) )) (PreH24 : (WindowMaxValue l ((i - k ) + 1 ) (i + 1 ) (Znth (Znth head q_l 0) l 0) )),
  (IntArray.full nums n l )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg out out_idx ((n - k ) + 1 ) )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
|--
  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (q_l)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= head) ”
  &&  “ (head < tail) ”
  &&  “ (tail <= (i + 1 )) ”
  &&  “ (head < n) ”
  &&  “ (0 <= (Znth head q_l 0)) ”
  &&  “ ((Znth head q_l 0) < n) ”
  &&  “ (out_idx = ((i - k ) + 1 )) ”
  &&  “ (0 <= out_idx) ”
  &&  “ (out_idx < ((n - k ) + 1 )) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  “ (((@Zlength Z) (out_l)) = out_idx) ”
  &&  “ (SWMOutputPrefix l k out_idx out_l ) ”
  &&  “ (SWMQueueState l q_l head tail (i + 1 ) k ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ ((@Forall Z) (Z.gt (n)) ((@sublist Z) (head) (tail) (q_l)) ) ”
  &&  “ (WindowMaxValue l ((i - k ) + 1 ) (i + 1 ) (Znth (Znth head q_l 0) l 0) ) ”
  &&  (((out + (out_idx * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out (out_idx + 1 ) ((n - k ) + 1 ) )
  **  (IntArray.full nums n l )
  **  (IntArray.full ( &( "q" ) ) n q_l )
  **  (IntArray.seg out 0 out_idx out_l )
  **  (IntArray.undef_seg ( &( "q" ) ) n 100000 )
.

Module Type VC_Correct.


Axiom proof_of_maxSlidingWindow_safety_wit_1 : maxSlidingWindow_safety_wit_1.
Axiom proof_of_maxSlidingWindow_safety_wit_2 : maxSlidingWindow_safety_wit_2.
Axiom proof_of_maxSlidingWindow_safety_wit_3 : maxSlidingWindow_safety_wit_3.
Axiom proof_of_maxSlidingWindow_safety_wit_4 : maxSlidingWindow_safety_wit_4.
Axiom proof_of_maxSlidingWindow_safety_wit_5 : maxSlidingWindow_safety_wit_5.
Axiom proof_of_maxSlidingWindow_safety_wit_6 : maxSlidingWindow_safety_wit_6.
Axiom proof_of_maxSlidingWindow_safety_wit_7 : maxSlidingWindow_safety_wit_7.
Axiom proof_of_maxSlidingWindow_safety_wit_8 : maxSlidingWindow_safety_wit_8.
Axiom proof_of_maxSlidingWindow_safety_wit_9 : maxSlidingWindow_safety_wit_9.
Axiom proof_of_maxSlidingWindow_safety_wit_10 : maxSlidingWindow_safety_wit_10.
Axiom proof_of_maxSlidingWindow_safety_wit_11 : maxSlidingWindow_safety_wit_11.
Axiom proof_of_maxSlidingWindow_safety_wit_12 : maxSlidingWindow_safety_wit_12.
Axiom proof_of_maxSlidingWindow_safety_wit_13 : maxSlidingWindow_safety_wit_13.
Axiom proof_of_maxSlidingWindow_safety_wit_14 : maxSlidingWindow_safety_wit_14.
Axiom proof_of_maxSlidingWindow_safety_wit_15 : maxSlidingWindow_safety_wit_15.
Axiom proof_of_maxSlidingWindow_safety_wit_16 : maxSlidingWindow_safety_wit_16.
Axiom proof_of_maxSlidingWindow_safety_wit_17 : maxSlidingWindow_safety_wit_17.
Axiom proof_of_maxSlidingWindow_safety_wit_18 : maxSlidingWindow_safety_wit_18.
Axiom proof_of_maxSlidingWindow_safety_wit_19 : maxSlidingWindow_safety_wit_19.
Axiom proof_of_maxSlidingWindow_safety_wit_20 : maxSlidingWindow_safety_wit_20.
Axiom proof_of_maxSlidingWindow_safety_wit_21 : maxSlidingWindow_safety_wit_21.
Axiom proof_of_maxSlidingWindow_safety_wit_22 : maxSlidingWindow_safety_wit_22.
Axiom proof_of_maxSlidingWindow_safety_wit_23 : maxSlidingWindow_safety_wit_23.
Axiom proof_of_maxSlidingWindow_safety_wit_24 : maxSlidingWindow_safety_wit_24.
Axiom proof_of_maxSlidingWindow_safety_wit_25 : maxSlidingWindow_safety_wit_25.
Axiom proof_of_maxSlidingWindow_entail_wit_1 : maxSlidingWindow_entail_wit_1.
Axiom proof_of_maxSlidingWindow_entail_wit_2 : maxSlidingWindow_entail_wit_2.
Axiom proof_of_maxSlidingWindow_entail_wit_3 : maxSlidingWindow_entail_wit_3.
Axiom proof_of_maxSlidingWindow_entail_wit_4 : maxSlidingWindow_entail_wit_4.
Axiom proof_of_maxSlidingWindow_entail_wit_5 : maxSlidingWindow_entail_wit_5.
Axiom proof_of_maxSlidingWindow_entail_wit_6_1 : maxSlidingWindow_entail_wit_6_1.
Axiom proof_of_maxSlidingWindow_entail_wit_6_2 : maxSlidingWindow_entail_wit_6_2.
Axiom proof_of_maxSlidingWindow_entail_wit_7 : maxSlidingWindow_entail_wit_7.
Axiom proof_of_maxSlidingWindow_entail_wit_8_1 : maxSlidingWindow_entail_wit_8_1.
Axiom proof_of_maxSlidingWindow_entail_wit_8_2 : maxSlidingWindow_entail_wit_8_2.
Axiom proof_of_maxSlidingWindow_entail_wit_9 : maxSlidingWindow_entail_wit_9.
Axiom proof_of_maxSlidingWindow_entail_wit_10_1 : maxSlidingWindow_entail_wit_10_1.
Axiom proof_of_maxSlidingWindow_entail_wit_10_2 : maxSlidingWindow_entail_wit_10_2.
Axiom proof_of_maxSlidingWindow_entail_wit_11 : maxSlidingWindow_entail_wit_11.
Axiom proof_of_maxSlidingWindow_entail_wit_12 : maxSlidingWindow_entail_wit_12.
Axiom proof_of_maxSlidingWindow_return_wit_1 : maxSlidingWindow_return_wit_1.
Axiom proof_of_maxSlidingWindow_partial_solve_wit_1 : maxSlidingWindow_partial_solve_wit_1.
Axiom proof_of_maxSlidingWindow_partial_solve_wit_2 : maxSlidingWindow_partial_solve_wit_2.
Axiom proof_of_maxSlidingWindow_partial_solve_wit_3 : maxSlidingWindow_partial_solve_wit_3.
Axiom proof_of_maxSlidingWindow_partial_solve_wit_4 : maxSlidingWindow_partial_solve_wit_4.
Axiom proof_of_maxSlidingWindow_partial_solve_wit_5 : maxSlidingWindow_partial_solve_wit_5.
Axiom proof_of_maxSlidingWindow_partial_solve_wit_6 : maxSlidingWindow_partial_solve_wit_6.
Axiom proof_of_maxSlidingWindow_partial_solve_wit_7 : maxSlidingWindow_partial_solve_wit_7.
Axiom proof_of_maxSlidingWindow_partial_solve_wit_8 : maxSlidingWindow_partial_solve_wit_8.
Axiom proof_of_maxSlidingWindow_partial_solve_wit_9 : maxSlidingWindow_partial_solve_wit_9.
Axiom proof_of_maxSlidingWindow_partial_solve_wit_10 : maxSlidingWindow_partial_solve_wit_10.

End VC_Correct.
