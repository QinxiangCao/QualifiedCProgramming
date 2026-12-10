From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32.[105];  * i32], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (ins: (@list (@list Z))),
ALL (xrows: (@list (@list Z))),
HoareFun ([i32; i32; i32;  * i32.[105];  * i32], void)%ctype
  (fun '((_ as n), ((_ as m), ((_ as k), ((_ as x), (_ as lock))))) =>
  (“ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (n * m ))) -> ((0 <= (Znth j ((@concat Z) (ins)) 0)) /\ ((Znth j ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Zlength Z) ((Znth i ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@Zlength Z) ((Znth i xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth i xrows inhabitant))) = (Znth i ins inhabitant)))) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.undef_full lock n )))
  (fun '((_ as n), ((_ as m), ((_ as k), ((_ as x), (_ as lock))))) (_ : unit) =>
  (EX (out: (@list Z)) ,
  “ (Spec k ins out ) ”
  &&  “ (((@Zlength Z) (out)) = n) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n out )))
  F.
End solver.
Module memset.
Definition default : naive_C_Rules.Spec ([ * void; i32; u32],  * void)%ctype :=
  fun F =>
HoareFun ([ * void; i32; u32],  * void)%ctype
  (fun '((_ as dst), ((_ as c), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (c = 0) ”
  &&  (UCharArray.undef_full dst n )))
  (fun '((_ as dst), ((_ as c), (_ as n))) retval =>
  (“ (retval = dst) ”
  &&  (UCharArray.full dst n ((@repeat_Z Z) (0) (n)) )))
  F.
End memset.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module memset.
Definition default : Assertion :=
  func_ptr_spec ( &( "memset" ) ) Specs.memset.default.
End memset.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < (n * m ))) -> ((0 <= (Znth j ((@concat Z) (ins)) 0)) /\ ((Znth j ((@concat Z) (ins)) 0) <= k)))) (PreH9 : (n = ((@Zlength (@list Z)) (ins)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Zlength Z) ((Znth i ins inhabitant))) = m))) (PreH11 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@Zlength Z) ((Znth i xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth i xrows inhabitant))) = (Znth i ins inhabitant))))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
  **  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Z) (0) (105)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.undef_full lock n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)),
  (IntArray.seg lock 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg lock (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Z) (0) (105)) )
  **  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_3 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)),
  (IntArray.seg lock 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg lock (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Z) (0) (105)) )
  **  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.seg lock 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg lock i n )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Z) (0) (105)) )
  **  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.seg lock 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg lock i n )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Z) (0) (105)) )
  **  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_6 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH9 : (n = ((@Zlength (@list Z)) (ins)))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH11 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j )) (PreH16 : (DeadCellsThrough ins locks k j dead )) (PreH17 : (aligned_4 (( &( "writers" ) ) + (0 * sizeof(INT))) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (UCharArray.undef_full (( &( "writers" ) ) + (0 * sizeof(INT))) (sizeof(INT) * (k + 1 ) ) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH9 : (n = ((@Zlength (@list Z)) (ins)))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH11 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j )) (PreH16 : (DeadCellsThrough ins locks k j dead )) (PreH17 : (aligned_4 (( &( "writers" ) ) + (0 * sizeof(INT))) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (UCharArray.undef_full (( &( "writers" ) ) + (0 * sizeof(INT))) (sizeof(INT) * (k + 1 ) ) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH9 : (n = ((@Zlength (@list Z)) (ins)))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH11 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j )) (PreH16 : (DeadCellsThrough ins locks k j dead )) (PreH17 : (aligned_4 (( &( "writers" ) ) + (0 * sizeof(INT))) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (UCharArray.undef_full (( &( "writers" ) ) + (0 * sizeof(INT))) (sizeof(INT) * (k + 1 ) ) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_9 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH9 : (n = ((@Zlength (@list Z)) (ins)))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH11 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j )) (PreH16 : (DeadCellsThrough ins locks k j dead )) (PreH17 : (aligned_4 (( &( "writers" ) ) + (0 * sizeof(INT))) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (UCharArray.undef_full (( &( "writers" ) ) + (0 * sizeof(INT))) (sizeof(INT) * (k + 1 ) ) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH9 : (n = ((@Zlength (@list Z)) (ins)))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH11 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j )) (PreH16 : (DeadCellsThrough ins locks k j dead )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (LockTimesThrough ins locks j )) (PreH19 : (DeadCellsThrough ins locks k j dead )),
  (IntArray.seg ( &( "first" ) ) 1 (c + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) ((c - 1 )))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "first" ) ) (c + 1 ) 105 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (LockTimesThrough ins locks j )) (PreH19 : (DeadCellsThrough ins locks k j dead )),
  (IntArray.seg ( &( "first" ) ) 1 (c + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) ((c - 1 )))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "first" ) ) (c + 1 ) 105 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (LockTimesThrough ins locks j )) (PreH19 : (DeadCellsThrough ins locks k j dead )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Z) ((-1)) ((c - 1 ))) )
  **  (IntArray.undef_seg ( &( "first" ) ) c 105 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_14 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (LockTimesThrough ins locks j )) (PreH19 : (DeadCellsThrough ins locks k j dead )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Z) ((-1)) ((c - 1 ))) )
  **  (IntArray.undef_seg ( &( "first" ) ) c 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (LockTimesThrough ins locks j )) (PreH19 : (DeadCellsThrough ins locks k j dead )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Z) ((-1)) ((c - 1 ))) )
  **  (IntArray.undef_seg ( &( "first" ) ) c 105 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_16 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i locks 0) = 0)) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH20 : (DirectLockScan ins locks (j + 1 ) i )) (PreH21 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_17 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) <> 0)),
  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  ((( &( "c" ) )) # Int  |-> ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_18 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) <> 0)),
  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  ((( &( "c" ) )) # Int  |-> ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  ((( &( "c" ) )) # Int  |-> ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) ”
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  ((( &( "c" ) )) # Int  |-> ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) ”
).

Definition solver_safety_wit_19_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  ((( &( "c" ) )) # Int  |-> ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_19_split_goal_2 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  ((( &( "c" ) )) # Int  |-> ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((INT_MIN) <= ((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) ”
.

Definition solver_safety_wit_20 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  ((( &( "c" ) )) # Int  |-> ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_21 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.full ( &( "writers" ) ) (k + 1 ) ((@replace_Znth Z) (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  ((( &( "c" ) )) # Int  |-> ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_22 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 1 ) firsts 0) < 0)) (PreH2 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH4 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH5 : ((Znth i locks 0) = 0)) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins )) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH15 : (n = ((@Zlength (@list Z)) (ins)))) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH17 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH24 : (DirectLockScan ins locks (j + 1 ) i )) (PreH25 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH26 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) ((@replace_Znth Z) ((((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 1 )) (i) (firsts)) )
  **  (IntArray.full ( &( "writers" ) ) (k + 1 ) ((@replace_Znth Z) (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 1 ) firsts 0) < 0)) (PreH2 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH4 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH5 : ((Znth i locks 0) = 0)) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins )) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH15 : (n = ((@Zlength (@list Z)) (ins)))) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH17 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH24 : (DirectLockScan ins locks (j + 1 ) i )) (PreH25 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH26 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) ((@replace_Znth Z) ((((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 1 )) (i) (firsts)) )
  **  (IntArray.full ( &( "writers" ) ) (k + 1 ) ((@replace_Znth Z) (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 1 ) firsts 0) >= 0)) (PreH2 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH4 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH5 : ((Znth i locks 0) = 0)) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins )) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH15 : (n = ((@Zlength (@list Z)) (ins)))) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH17 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH24 : (DirectLockScan ins locks (j + 1 ) i )) (PreH25 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH26 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.full ( &( "writers" ) ) (k + 1 ) ((@replace_Znth Z) (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_25 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 1 ) firsts 0) >= 0)) (PreH2 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH4 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH5 : ((Znth i locks 0) = 0)) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins )) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH15 : (n = ((@Zlength (@list Z)) (ins)))) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH17 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH24 : (DirectLockScan ins locks (j + 1 ) i )) (PreH25 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH26 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.full ( &( "writers" ) ) (k + 1 ) ((@replace_Znth Z) (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_26 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i locks 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH20 : (DirectLockScan ins locks (j + 1 ) i )) (PreH21 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_27 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i locks 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH20 : (DirectLockScan ins locks (j + 1 ) i )) (PreH21 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_28 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = 0)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH21 : (DirectLockScan ins locks (j + 1 ) i )) (PreH22 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_29 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = 0)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH21 : (DirectLockScan ins locks (j + 1 ) i )) (PreH22 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_30 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) <> 0)),
  (IntArray.full lock n ((@replace_Znth Z) (i) ((j + 1 )) (locks)) )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_31 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) <> 0)),
  (IntArray.full lock n ((@replace_Znth Z) (i) ((j + 1 )) (locks)) )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_32 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH19 : (DirectLockScan ins locks (j + 1 ) i )) (PreH20 : (WriterCounts ins locks (j + 1 ) i k counts )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_33 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_34 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (c - 0 ) counts 0) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1 ))) (PreH19 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_35 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (c - 0 ) counts 0) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1 ))) (PreH19 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ( &( "cell_locked" ) ) 105 ((@replace_Znth Z) (c) (1) (dead)) )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_36 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = c)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_37 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = c)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_38 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = c)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (IntArray.full lock n ((@replace_Znth Z) (i) ((j + 1 )) (locks)) )
  **  (IntArray2.full x n 105 xrows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_39 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = c)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (IntArray.full lock n ((@replace_Znth Z) (i) ((j + 1 )) (locks)) )
  **  (IntArray2.full x n 105 xrows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_40 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i locks 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (2 <= (Znth c counts 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH23 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH24 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_41 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i locks 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (2 <= (Znth c counts 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH23 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH24 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_42 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> c)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_43 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> c)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_44 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_45 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_46 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= k)) (PreH18 : (2 <= (Znth c counts 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH22 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH23 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_47 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= k)) (PreH18 : (2 <= (Znth c counts 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH22 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH23 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_48 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (c - 0 ) counts 0) < 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1 ))) (PreH19 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_49 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (c - 0 ) counts 0) < 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1 ))) (PreH19 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "lock" ) )) # Ptr  |-> lock)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < (n * m ))) -> ((0 <= (Znth j ((@concat Z) (ins)) 0)) /\ ((Znth j ((@concat Z) (ins)) 0) <= k)))) (PreH9 : (n = ((@Zlength (@list Z)) (ins)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Zlength Z) ((Znth i ins inhabitant))) = m))) (PreH11 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@Zlength Z) ((Znth i xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth i xrows inhabitant))) = (Znth i ins inhabitant))))),
  (IntArray.undef_full ( &( "first" ) ) 105 )
  **  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Z) (0) (105)) )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.undef_full lock n )
|--
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.seg lock 0 0 ((@repeat_Z Z) (0) (0)) )
  **  (IntArray.undef_seg lock 0 n )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Z) (0) (105)) )
  **  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < (n * m ))) -> ((0 <= (Znth j ((@concat Z) (ins)) 0)) /\ ((Znth j ((@concat Z) (ins)) 0) <= k)))) (PreH9 : (n = ((@Zlength (@list Z)) (ins)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Zlength Z) ((Znth i ins inhabitant))) = m))) (PreH11 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@Zlength Z) ((Znth i xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth i xrows inhabitant))) = (Znth i ins inhabitant))))),
  TT && emp 
|--
  “ (((@repeat_Z Z) (0) (0)) = (@nil Z)) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < (n * m ))) -> ((0 <= (Znth j ((@concat Z) (ins)) 0)) /\ ((Znth j ((@concat Z) (ins)) 0) <= k)))) (PreH9 : (n = ((@Zlength (@list Z)) (ins)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Zlength Z) ((Znth i ins inhabitant))) = m))) (PreH11 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@Zlength Z) ((Znth i xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth i xrows inhabitant))) = (Znth i ins inhabitant))))),
  (((@repeat_Z Z) (0) (0)) = (@nil Z))
.

Definition solver_entail_wit_2 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)),
  (IntArray.seg lock 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg lock (i + 1 ) n )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Z) (0) (105)) )
  **  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.seg lock 0 (i + 1 ) ((@repeat_Z Z) (0) ((i + 1 ))) )
  **  (IntArray.undef_seg lock (i + 1 ) n )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Z) (0) (105)) )
  **  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 )))) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)),
  (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 ))))
.

Definition solver_entail_wit_3 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.seg lock 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg lock i n )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Z) (0) (105)) )
  **  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  EX (locks: (@list Z))  (dead: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (LockTimesThrough ins locks 0 ) ”
  &&  “ (DeadCellsThrough ins locks k 0 dead ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)),
  TT && emp 
|--
  “ (DeadCellsThrough ins ((@repeat_Z Z) (0) (i)) k 0 ((@repeat_Z Z) (0) (105)) ) ”
  &&  “ (LockTimesThrough ins ((@repeat_Z Z) (0) (i)) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)),
  (DeadCellsThrough ins ((@repeat_Z Z) (0) (i)) k 0 ((@repeat_Z Z) (0) (105)) )
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)),
  (LockTimesThrough ins ((@repeat_Z Z) (0) (i)) 0 )
.

Definition solver_entail_wit_4 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j )) (PreH17 : (DeadCellsThrough ins locks k j dead )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (LockTimesThrough ins locks_2 j ) ”
  &&  “ (DeadCellsThrough ins locks_2 k j dead_2 ) ”
  &&  “ (aligned_4 (( &( "writers" ) ) + (0 * sizeof(INT))) ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (UCharArray.undef_full (( &( "writers" ) ) + (0 * sizeof(INT))) (sizeof(INT) * (k + 1 ) ) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j )) (PreH17 : (DeadCellsThrough ins locks k j dead )),
  (IntArray.undef_full ( &( "writers" ) ) 105 )
|--
  “ (aligned_4 (( &( "writers" ) ) + (0 * sizeof(INT))) ) ”
  &&  (UCharArray.undef_full (( &( "writers" ) ) + (0 * sizeof(INT))) (sizeof(INT) * (k + 1 ) ) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j )) (PreH17 : (DeadCellsThrough ins locks k j dead )),
  (IntArray.undef_full ( &( "writers" ) ) 105 )
|--
  “ (aligned_4 (( &( "writers" ) ) + (0 * sizeof(INT))) ) ”
.

Definition solver_entail_wit_4_split_goal_spatial :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j )) (PreH17 : (DeadCellsThrough ins locks k j dead )),
  (IntArray.undef_full ( &( "writers" ) ) 105 )
|--
  (UCharArray.undef_full (( &( "writers" ) ) + (0 * sizeof(INT))) (sizeof(INT) * (k + 1 ) ) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
.

Definition solver_entail_wit_5 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (( &( "writers" ) ) + (0 * sizeof(INT))))) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (LockTimesThrough ins locks j )) (PreH17 : (DeadCellsThrough ins locks k j dead )) (PreH18 : (aligned_4 (( &( "writers" ) ) + (0 * sizeof(INT))) )),
  (UCharArray.full (( &( "writers" ) ) + (0 * sizeof(INT))) (sizeof(INT) * (k + 1 ) ) ((@repeat_Z Z) (0) ((sizeof(INT) * (k + 1 ) ))) )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (LockTimesThrough ins locks_2 j ) ”
  &&  “ (DeadCellsThrough ins locks_2 k j dead_2 ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (( &( "writers" ) ) + (0 * sizeof(INT))))) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (LockTimesThrough ins locks j )) (PreH17 : (DeadCellsThrough ins locks k j dead )) (PreH18 : (aligned_4 (( &( "writers" ) ) + (0 * sizeof(INT))) )),
  (UCharArray.full (( &( "writers" ) ) + (0 * sizeof(INT))) (sizeof(INT) * (k + 1 ) ) ((@repeat_Z Z) (0) ((sizeof(INT) * (k + 1 ) ))) )
|--
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
).

Definition solver_entail_wit_5_split_goal_spatial :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (( &( "writers" ) ) + (0 * sizeof(INT))))) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (LockTimesThrough ins locks j )) (PreH17 : (DeadCellsThrough ins locks k j dead )) (PreH18 : (aligned_4 (( &( "writers" ) ) + (0 * sizeof(INT))) )),
  (UCharArray.full (( &( "writers" ) ) + (0 * sizeof(INT))) (sizeof(INT) * (k + 1 ) ) ((@repeat_Z Z) (0) ((sizeof(INT) * (k + 1 ) ))) )
|--
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
.

Definition solver_entail_wit_6 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH9 : (n = ((@Zlength (@list Z)) (ins)))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH11 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j )) (PreH16 : (DeadCellsThrough ins locks k j dead )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ (LockTimesThrough ins locks_2 j ) ”
  &&  “ (DeadCellsThrough ins locks_2 k j dead_2 ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 1 ((@repeat_Z Z) ((-1)) ((1 - 1 ))) )
  **  (IntArray.undef_seg ( &( "first" ) ) 1 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH9 : (n = ((@Zlength (@list Z)) (ins)))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH11 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j )) (PreH16 : (DeadCellsThrough ins locks k j dead )),
  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  “ (((@repeat_Z Z) ((-1)) ((1 - 1 ))) = (@nil Z)) ”
  &&  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.undef_seg ( &( "first" ) ) 1 105 )
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH9 : (n = ((@Zlength (@list Z)) (ins)))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH11 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j )) (PreH16 : (DeadCellsThrough ins locks k j dead )),
  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  “ (((@repeat_Z Z) ((-1)) ((1 - 1 ))) = (@nil Z)) ”
.

Definition solver_entail_wit_6_split_goal_spatial :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH9 : (n = ((@Zlength (@list Z)) (ins)))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH11 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j )) (PreH16 : (DeadCellsThrough ins locks k j dead )),
  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.undef_seg ( &( "first" ) ) 1 105 )
.

Definition solver_entail_wit_7 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (LockTimesThrough ins locks j )) (PreH19 : (DeadCellsThrough ins locks k j dead )),
  (IntArray.seg ( &( "first" ) ) 1 (c + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) ((c - 1 )))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "first" ) ) (c + 1 ) 105 )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= (k + 1 )) ”
  &&  “ (LockTimesThrough ins locks_2 j ) ”
  &&  “ (DeadCellsThrough ins locks_2 k j dead_2 ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (c + 1 ) ((@repeat_Z Z) ((-1)) (((c + 1 ) - 1 ))) )
  **  (IntArray.undef_seg ( &( "first" ) ) (c + 1 ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (LockTimesThrough ins locks j )) (PreH19 : (DeadCellsThrough ins locks k j dead )),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) ((-1)) ((c - 1 )))) (((@cons Z) ((-1)) ((@nil Z))))) = ((@repeat_Z Z) ((-1)) (((c + 1 ) - 1 )))) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (LockTimesThrough ins locks j )) (PreH19 : (DeadCellsThrough ins locks k j dead )),
  (((@app Z) (((@repeat_Z Z) ((-1)) ((c - 1 )))) (((@cons Z) ((-1)) ((@nil Z))))) = ((@repeat_Z Z) ((-1)) (((c + 1 ) - 1 ))))
.

Definition solver_entail_wit_8 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (LockTimesThrough ins locks j )) (PreH19 : (DeadCellsThrough ins locks k j dead )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Z) ((-1)) ((c - 1 ))) )
  **  (IntArray.undef_seg ( &( "first" ) ) c 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z))  (counts: (@list Z))  (firsts: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (DeadCellsBefore ins locks_2 k (j + 1 ) dead_2 ) ”
  &&  “ (DirectLockScan ins locks_2 (j + 1 ) 0 ) ”
  &&  “ (WriterCounts ins locks_2 (j + 1 ) 0 k counts ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (LockTimesThrough ins locks j )) (PreH19 : (DeadCellsThrough ins locks k j dead )),
  (IntArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Z) ((-1)) ((c - 1 ))) )
|--
  EX (firsts: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (DeadCellsBefore ins locks k (j + 1 ) dead ) ”
  &&  “ (DirectLockScan ins locks (j + 1 ) 0 ) ”
  &&  “ (WriterCounts ins locks (j + 1 ) 0 k ((@repeat_Z Z) (0) ((k + 1 ))) ) ”
  &&  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
).

Definition solver_entail_wit_9 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH21 : (DirectLockScan ins locks (j + 1 ) i )) (PreH22 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k) ”
  &&  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0) ”
  &&  “ ((Znth i locks 0) = 0) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (DeadCellsBefore ins locks k (j + 1 ) dead ) ”
  &&  “ (DirectLockScan ins locks (j + 1 ) i ) ”
  &&  “ (WriterCounts ins locks (j + 1 ) i k counts ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH21 : (DirectLockScan ins locks (j + 1 ) i )) (PreH22 : (WriterCounts ins locks (j + 1 ) i k counts )),
  TT && emp 
|--
  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k) ”
  &&  “ (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) ”
  &&  emp
).

Definition solver_entail_wit_9_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH21 : (DirectLockScan ins locks (j + 1 ) i )) (PreH22 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)
.

Definition solver_entail_wit_9_split_goal_2 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH21 : (DirectLockScan ins locks (j + 1 ) i )) (PreH22 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))
.

Definition solver_entail_wit_10_1 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 1 ) firsts 0) < 0)) (PreH2 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH4 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH5 : ((Znth i locks 0) = 0)) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins )) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH15 : (n = ((@Zlength (@list Z)) (ins)))) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH17 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH24 : (DirectLockScan ins locks (j + 1 ) i )) (PreH25 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH26 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) ((@replace_Znth Z) ((((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 1 )) (i) (firsts)) )
  **  (IntArray.full ( &( "writers" ) ) (k + 1 ) ((@replace_Znth Z) (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z))  (counts_2: (@list Z))  (firsts_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (DeadCellsBefore ins locks_2 k (j + 1 ) dead_2 ) ”
  &&  “ (DirectLockScan ins locks_2 (j + 1 ) (i + 1 ) ) ”
  &&  “ (WriterCounts ins locks_2 (j + 1 ) (i + 1 ) k counts_2 ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts_2 )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts_2 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 1 ) firsts 0) < 0)) (PreH2 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH4 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH5 : ((Znth i locks 0) = 0)) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins )) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH15 : (n = ((@Zlength (@list Z)) (ins)))) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH17 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH24 : (DirectLockScan ins locks (j + 1 ) i )) (PreH25 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH26 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.full ( &( "writers" ) ) (k + 1 ) ((@replace_Znth Z) (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) (counts)) )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (DeadCellsBefore ins locks k (j + 1 ) dead ) ”
  &&  “ (DirectLockScan ins locks (j + 1 ) (i + 1 ) ) ”
  &&  “ (WriterCounts ins locks (j + 1 ) (i + 1 ) k counts_2 ) ”
  &&  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts_2 )
).

Definition solver_entail_wit_10_2 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 1 ) firsts 0) >= 0)) (PreH2 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH4 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH5 : ((Znth i locks 0) = 0)) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins )) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH15 : (n = ((@Zlength (@list Z)) (ins)))) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH17 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH24 : (DirectLockScan ins locks (j + 1 ) i )) (PreH25 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH26 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.full ( &( "writers" ) ) (k + 1 ) ((@replace_Znth Z) (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z))  (counts_2: (@list Z))  (firsts_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (DeadCellsBefore ins locks_2 k (j + 1 ) dead_2 ) ”
  &&  “ (DirectLockScan ins locks_2 (j + 1 ) (i + 1 ) ) ”
  &&  “ (WriterCounts ins locks_2 (j + 1 ) (i + 1 ) k counts_2 ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts_2 )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts_2 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 1 ) firsts 0) >= 0)) (PreH2 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH4 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH5 : ((Znth i locks 0) = 0)) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins )) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH15 : (n = ((@Zlength (@list Z)) (ins)))) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH17 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH24 : (DirectLockScan ins locks (j + 1 ) i )) (PreH25 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH26 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.full ( &( "writers" ) ) (k + 1 ) ((@replace_Znth Z) (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) (counts)) )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (DeadCellsBefore ins locks k (j + 1 ) dead ) ”
  &&  “ (DirectLockScan ins locks (j + 1 ) (i + 1 ) ) ”
  &&  “ (WriterCounts ins locks (j + 1 ) (i + 1 ) k counts_2 ) ”
  &&  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts_2 )
).

Definition solver_entail_wit_10_3 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i locks 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH20 : (DirectLockScan ins locks (j + 1 ) i )) (PreH21 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (IntArray.full lock n locks )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z))  (counts_2: (@list Z))  (firsts_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (DeadCellsBefore ins locks_2 k (j + 1 ) dead_2 ) ”
  &&  “ (DirectLockScan ins locks_2 (j + 1 ) (i + 1 ) ) ”
  &&  “ (WriterCounts ins locks_2 (j + 1 ) (i + 1 ) k counts_2 ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts_2 )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts_2 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i locks 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH20 : (DirectLockScan ins locks (j + 1 ) i )) (PreH21 : (WriterCounts ins locks (j + 1 ) i k counts )),
  TT && emp 
|--
  “ (WriterCounts ins locks (j + 1 ) (i + 1 ) k counts ) ”
  &&  “ (DirectLockScan ins locks (j + 1 ) (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_10_3_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i locks 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH20 : (DirectLockScan ins locks (j + 1 ) i )) (PreH21 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (WriterCounts ins locks (j + 1 ) (i + 1 ) k counts )
.

Definition solver_entail_wit_10_3_split_goal_2 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i locks 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH20 : (DirectLockScan ins locks (j + 1 ) i )) (PreH21 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (DirectLockScan ins locks (j + 1 ) (i + 1 ) )
.

Definition solver_entail_wit_10_4 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = 0)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH21 : (DirectLockScan ins locks (j + 1 ) i )) (PreH22 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z))  (counts_2: (@list Z))  (firsts_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (DeadCellsBefore ins locks_2 k (j + 1 ) dead_2 ) ”
  &&  “ (DirectLockScan ins locks_2 (j + 1 ) (i + 1 ) ) ”
  &&  “ (WriterCounts ins locks_2 (j + 1 ) (i + 1 ) k counts_2 ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts_2 )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts_2 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = 0)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH21 : (DirectLockScan ins locks (j + 1 ) i )) (PreH22 : (WriterCounts ins locks (j + 1 ) i k counts )),
  TT && emp 
|--
  “ (WriterCounts ins locks (j + 1 ) (i + 1 ) k counts ) ”
  &&  “ (DirectLockScan ins locks (j + 1 ) (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_10_4_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = 0)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH21 : (DirectLockScan ins locks (j + 1 ) i )) (PreH22 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (WriterCounts ins locks (j + 1 ) (i + 1 ) k counts )
.

Definition solver_entail_wit_10_4_split_goal_2 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = 0)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH21 : (DirectLockScan ins locks (j + 1 ) i )) (PreH22 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (DirectLockScan ins locks (j + 1 ) (i + 1 ) )
.

Definition solver_entail_wit_10_5 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) <> 0)),
  (IntArray.full lock n ((@replace_Znth Z) (i) ((j + 1 )) (locks)) )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z))  (counts_2: (@list Z))  (firsts_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (DeadCellsBefore ins locks_2 k (j + 1 ) dead_2 ) ”
  &&  “ (DirectLockScan ins locks_2 (j + 1 ) (i + 1 ) ) ”
  &&  “ (WriterCounts ins locks_2 (j + 1 ) (i + 1 ) k counts_2 ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts_2 )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts_2 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) <> 0)),
  TT && emp 
|--
  “ (WriterCounts ins ((@replace_Znth Z) (i) ((j + 1 )) (locks)) (j + 1 ) (i + 1 ) k counts ) ”
  &&  “ (DirectLockScan ins ((@replace_Znth Z) (i) ((j + 1 )) (locks)) (j + 1 ) (i + 1 ) ) ”
  &&  “ (DeadCellsBefore ins ((@replace_Znth Z) (i) ((j + 1 )) (locks)) k (j + 1 ) dead ) ”
  &&  emp
).

Definition solver_entail_wit_10_5_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) <> 0)),
  (WriterCounts ins ((@replace_Znth Z) (i) ((j + 1 )) (locks)) (j + 1 ) (i + 1 ) k counts )
.

Definition solver_entail_wit_10_5_split_goal_2 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) <> 0)),
  (DirectLockScan ins ((@replace_Znth Z) (i) ((j + 1 )) (locks)) (j + 1 ) (i + 1 ) )
.

Definition solver_entail_wit_10_5_split_goal_3 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) <> 0)),
  (DeadCellsBefore ins ((@replace_Znth Z) (i) ((j + 1 )) (locks)) k (j + 1 ) dead )
.

Definition solver_entail_wit_11 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH19 : (DirectLockScan ins locks (j + 1 ) i )) (PreH20 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z))  (counts_2: (@list Z))  (firsts_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ (WriterCounts ins locks_2 (j + 1 ) n k counts_2 ) ”
  &&  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1 ) 1 dead_2 ) ”
  &&  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1 ) 1 0 ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts_2 )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts_2 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH19 : (DirectLockScan ins locks (j + 1 ) i )) (PreH20 : (WriterCounts ins locks (j + 1 ) i k counts )),
  TT && emp 
|--
  “ (CollisionClosurePrefix ins locks counts (j + 1 ) 1 0 ) ”
  &&  “ (CellMarksPrefix ins locks counts k (j + 1 ) 1 dead ) ”
  &&  “ (WriterCounts ins locks (j + 1 ) n k counts ) ”
  &&  emp
).

Definition solver_entail_wit_11_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH19 : (DirectLockScan ins locks (j + 1 ) i )) (PreH20 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (CollisionClosurePrefix ins locks counts (j + 1 ) 1 0 )
.

Definition solver_entail_wit_11_split_goal_2 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH19 : (DirectLockScan ins locks (j + 1 ) i )) (PreH20 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (CellMarksPrefix ins locks counts k (j + 1 ) 1 dead )
.

Definition solver_entail_wit_11_split_goal_3 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH19 : (DirectLockScan ins locks (j + 1 ) i )) (PreH20 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (WriterCounts ins locks (j + 1 ) n k counts )
.

Definition solver_entail_wit_12 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (c - 0 ) counts 0) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1 ))) (PreH19 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (IntArray.full ( &( "cell_locked" ) ) 105 ((@replace_Znth Z) (c) (1) (dead)) )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z))  (counts_2: (@list Z))  (firsts_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= k) ”
  &&  “ (2 <= (Znth c counts_2 0)) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (WriterCounts ins locks_2 (j + 1 ) n k counts_2 ) ”
  &&  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1 ) (c + 1 ) dead_2 ) ”
  &&  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1 ) c 0 ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts_2 )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts_2 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (c - 0 ) counts 0) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1 ))) (PreH19 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  TT && emp 
|--
  “ (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) ((@replace_Znth Z) (c) (1) (dead)) ) ”
  &&  “ (2 <= (Znth c counts 0)) ”
  &&  emp
).

Definition solver_entail_wit_12_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (c - 0 ) counts 0) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1 ))) (PreH19 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) ((@replace_Znth Z) (c) (1) (dead)) )
.

Definition solver_entail_wit_12_split_goal_2 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (c - 0 ) counts 0) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1 ))) (PreH19 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (2 <= (Znth c counts 0))
.

Definition solver_entail_wit_13_1 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = c)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (IntArray.full lock n ((@replace_Znth Z) (i) ((j + 1 )) (locks)) )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z))  (counts_2: (@list Z))  (firsts_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= k) ”
  &&  “ (2 <= (Znth c counts_2 0)) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (WriterCounts ins locks_2 (j + 1 ) n k counts_2 ) ”
  &&  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1 ) (c + 1 ) dead_2 ) ”
  &&  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1 ) c (i + 1 ) ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts_2 )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts_2 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = c)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  TT && emp 
|--
  “ (CollisionClosurePrefix ins ((@replace_Znth Z) (i) ((j + 1 )) (locks)) counts (j + 1 ) c (i + 1 ) ) ”
  &&  “ (CellMarksPrefix ins ((@replace_Znth Z) (i) ((j + 1 )) (locks)) counts k (j + 1 ) (c + 1 ) dead ) ”
  &&  “ (WriterCounts ins ((@replace_Znth Z) (i) ((j + 1 )) (locks)) (j + 1 ) n k counts ) ”
  &&  emp
).

Definition solver_entail_wit_13_1_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = c)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (CollisionClosurePrefix ins ((@replace_Znth Z) (i) ((j + 1 )) (locks)) counts (j + 1 ) c (i + 1 ) )
.

Definition solver_entail_wit_13_1_split_goal_2 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = c)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (CellMarksPrefix ins ((@replace_Znth Z) (i) ((j + 1 )) (locks)) counts k (j + 1 ) (c + 1 ) dead )
.

Definition solver_entail_wit_13_1_split_goal_3 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = c)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (WriterCounts ins ((@replace_Znth Z) (i) ((j + 1 )) (locks)) (j + 1 ) n k counts )
.

Definition solver_entail_wit_13_2 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i locks 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (2 <= (Znth c counts 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH23 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH24 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (IntArray.full lock n locks )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z))  (counts_2: (@list Z))  (firsts_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= k) ”
  &&  “ (2 <= (Znth c counts_2 0)) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (WriterCounts ins locks_2 (j + 1 ) n k counts_2 ) ”
  &&  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1 ) (c + 1 ) dead_2 ) ”
  &&  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1 ) c (i + 1 ) ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts_2 )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts_2 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i locks 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (2 <= (Znth c counts 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH23 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH24 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  TT && emp 
|--
  “ (CollisionClosurePrefix ins locks counts (j + 1 ) c (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_13_2_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i locks 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (2 <= (Znth c counts 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH23 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH24 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (CollisionClosurePrefix ins locks counts (j + 1 ) c (i + 1 ) )
.

Definition solver_entail_wit_13_3 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> c)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z))  (counts_2: (@list Z))  (firsts_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= k) ”
  &&  “ (2 <= (Znth c counts_2 0)) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (WriterCounts ins locks_2 (j + 1 ) n k counts_2 ) ”
  &&  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1 ) (c + 1 ) dead_2 ) ”
  &&  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1 ) c (i + 1 ) ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts_2 )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts_2 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> c)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  TT && emp 
|--
  “ (CollisionClosurePrefix ins locks counts (j + 1 ) c (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_13_3_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> c)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (CollisionClosurePrefix ins locks counts (j + 1 ) c (i + 1 ) )
.

Definition solver_entail_wit_14 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= m) ”
  &&  “ (LockTimesThrough ins locks_2 (j + 1 ) ) ”
  &&  “ (DeadCellsThrough ins locks_2 k (j + 1 ) dead_2 ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (DeadCellsThrough ins locks k (j + 1 ) dead ) ”
  &&  “ (LockTimesThrough ins locks (j + 1 ) ) ”
  &&  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
).

Definition solver_entail_wit_14_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (DeadCellsThrough ins locks k (j + 1 ) dead ) ”
.

Definition solver_entail_wit_14_split_goal_2 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (LockTimesThrough ins locks (j + 1 ) ) ”
.

Definition solver_entail_wit_14_split_goal_spatial :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
.

Definition solver_entail_wit_15_1 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= k)) (PreH18 : (2 <= (Znth c counts 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH22 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH23 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z))  (counts_2: (@list Z))  (firsts_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= (k + 1 )) ”
  &&  “ (WriterCounts ins locks_2 (j + 1 ) n k counts_2 ) ”
  &&  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1 ) (c + 1 ) dead_2 ) ”
  &&  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1 ) (c + 1 ) 0 ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts_2 )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts_2 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= k)) (PreH18 : (2 <= (Znth c counts 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH22 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH23 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  TT && emp 
|--
  “ (CollisionClosurePrefix ins locks counts (j + 1 ) (c + 1 ) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_15_1_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= k)) (PreH18 : (2 <= (Znth c counts 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH22 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH23 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (CollisionClosurePrefix ins locks counts (j + 1 ) (c + 1 ) 0 )
.

Definition solver_entail_wit_15_2 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (c - 0 ) counts 0) < 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1 ))) (PreH19 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  EX (locks_2: (@list Z))  (dead_2: (@list Z))  (counts_2: (@list Z))  (firsts_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= (k + 1 )) ”
  &&  “ (WriterCounts ins locks_2 (j + 1 ) n k counts_2 ) ”
  &&  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1 ) (c + 1 ) dead_2 ) ”
  &&  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1 ) (c + 1 ) 0 ) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks_2 )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead_2 )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts_2 )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts_2 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (c - 0 ) counts 0) < 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1 ))) (PreH19 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  TT && emp 
|--
  “ (CollisionClosurePrefix ins locks counts (j + 1 ) (c + 1 ) 0 ) ”
  &&  “ (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead ) ”
  &&  emp
).

Definition solver_entail_wit_15_2_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (c - 0 ) counts 0) < 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1 ))) (PreH19 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (CollisionClosurePrefix ins locks counts (j + 1 ) (c + 1 ) 0 )
.

Definition solver_entail_wit_15_2_split_goal_2 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (c - 0 ) counts 0) < 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1 ))) (PreH19 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )
.

Definition solver_return_wit_1 :=
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j )) (PreH17 : (DeadCellsThrough ins locks k j dead )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
|--
  EX (out: (@list Z)) ,
  “ (Spec k ins out ) ”
  &&  “ (((@Zlength Z) (out)) = n) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n out )
) \/
(
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j )) (PreH17 : (DeadCellsThrough ins locks k j dead )),
  TT && emp 
|--
  “ (((@Zlength Z) (locks)) = n) ”
  &&  “ (Spec k ins locks ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j )) (PreH17 : (DeadCellsThrough ins locks k j dead )),
  (((@Zlength Z) (locks)) = n)
.

Definition solver_return_wit_1_split_goal_2 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j )) (PreH17 : (DeadCellsThrough ins locks k j dead )),
  (Spec k ins locks )
.

Definition solver_partial_solve_wit_1 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.seg lock 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg lock i n )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Z) (0) (105)) )
  **  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  (((lock + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg lock (i + 1 ) n )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.seg lock 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Z) (0) (105)) )
  **  (IntArray.undef_full ( &( "writers" ) ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
.

Definition solver_partial_solve_wit_2 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH9 : (n = ((@Zlength (@list Z)) (ins)))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH11 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j )) (PreH16 : (DeadCellsThrough ins locks k j dead )) (PreH17 : (aligned_4 (( &( "writers" ) ) + (0 * sizeof(INT))) )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (UCharArray.undef_full (( &( "writers" ) ) + (0 * sizeof(INT))) (sizeof(INT) * (k + 1 ) ) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
|--
  “ (0 <= (sizeof(INT) * (k + 1 ) )) ”
  &&  “ (0 = 0) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (LockTimesThrough ins locks j ) ”
  &&  “ (DeadCellsThrough ins locks k j dead ) ”
  &&  “ (aligned_4 (( &( "writers" ) ) + (0 * sizeof(INT))) ) ”
  &&  (UCharArray.undef_full (( &( "writers" ) ) + (0 * sizeof(INT))) (sizeof(INT) * (k + 1 ) ) )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_full ( &( "first" ) ) 105 )
.

Definition solver_partial_solve_wit_3 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (LockTimesThrough ins locks j )) (PreH19 : (DeadCellsThrough ins locks k j dead )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Z) ((-1)) ((c - 1 ))) )
  **  (IntArray.undef_seg ( &( "first" ) ) c 105 )
|--
  “ (c <= k) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= (k + 1 )) ”
  &&  “ (LockTimesThrough ins locks j ) ”
  &&  “ (DeadCellsThrough ins locks k j dead ) ”
  &&  (((( &( "first" ) ) + (c * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "first" ) ) (c + 1 ) 105 )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) ((@repeat_Z Z) (0) ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Z) ((-1)) ((c - 1 ))) )
.

Definition solver_partial_solve_wit_4 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH19 : (DirectLockScan ins locks (j + 1 ) i )) (PreH20 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (DeadCellsBefore ins locks k (j + 1 ) dead ) ”
  &&  “ (DirectLockScan ins locks (j + 1 ) i ) ”
  &&  “ (WriterCounts ins locks (j + 1 ) i k counts ) ”
  &&  (((lock + (i * sizeof(INT)))) # Int  |-> (Znth i locks 0))
  **  (IntArray.missing_i lock i 0 n locks )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
.

Definition solver_partial_solve_wit_5 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i locks 0) = 0)) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH20 : (DirectLockScan ins locks (j + 1 ) i )) (PreH21 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (IntArray.full lock n locks )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((Znth i locks 0) = 0) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (DeadCellsBefore ins locks k (j + 1 ) dead ) ”
  &&  “ (DirectLockScan ins locks (j + 1 ) i ) ”
  &&  “ (WriterCounts ins locks (j + 1 ) i k counts ) ”
  &&  ((((x + (i * (105 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))
  **  (IntArray.missing_i (x + (i * (105 * sizeof(INT)))) j 0 105 (Znth i xrows inhabitant) )
  **  (IntArray2.missing_i x i 0 n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
.

Definition solver_partial_solve_wit_6 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH21 : (DirectLockScan ins locks (j + 1 ) i )) (PreH22 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0) ”
  &&  “ ((Znth i locks 0) = 0) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (DeadCellsBefore ins locks k (j + 1 ) dead ) ”
  &&  “ (DirectLockScan ins locks (j + 1 ) i ) ”
  &&  “ (WriterCounts ins locks (j + 1 ) i k counts ) ”
  &&  ((((x + (i * (105 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))
  **  (IntArray.missing_i (x + (i * (105 * sizeof(INT)))) j 0 105 (Znth i xrows inhabitant) )
  **  (IntArray2.missing_i x i 0 n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
.

Definition solver_partial_solve_wit_7 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k) ”
  &&  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0) ”
  &&  “ ((Znth i locks 0) = 0) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (DeadCellsBefore ins locks k (j + 1 ) dead ) ”
  &&  “ (DirectLockScan ins locks (j + 1 ) i ) ”
  &&  “ (WriterCounts ins locks (j + 1 ) i k counts ) ”
  &&  (((( &( "cell_locked" ) ) + (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) * sizeof(INT)))) # Int  |-> (Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0))
  **  (IntArray.missing_i ( &( "cell_locked" ) ) ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) 0 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
.

Definition solver_partial_solve_wit_8 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) <> 0)),
  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k) ”
  &&  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0) ”
  &&  “ ((Znth i locks 0) = 0) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (DeadCellsBefore ins locks k (j + 1 ) dead ) ”
  &&  “ (DirectLockScan ins locks (j + 1 ) i ) ”
  &&  “ (WriterCounts ins locks (j + 1 ) i k counts ) ”
  &&  “ ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) <> 0) ”
  &&  (((lock + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i lock i 0 n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
.

Definition solver_partial_solve_wit_9 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k) ”
  &&  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0) ”
  &&  “ ((Znth i locks 0) = 0) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (DeadCellsBefore ins locks k (j + 1 ) dead ) ”
  &&  “ (DirectLockScan ins locks (j + 1 ) i ) ”
  &&  “ (WriterCounts ins locks (j + 1 ) i k counts ) ”
  &&  “ ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0) ”
  &&  (((( &( "writers" ) ) + (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) * sizeof(INT)))) # Int  |-> (Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0))
  **  (IntArray.missing_i ( &( "writers" ) ) ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) 0 (k + 1 ) counts )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
.

Definition solver_partial_solve_wit_10 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k) ”
  &&  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0) ”
  &&  “ ((Znth i locks 0) = 0) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (DeadCellsBefore ins locks k (j + 1 ) dead ) ”
  &&  “ (DirectLockScan ins locks (j + 1 ) i ) ”
  &&  “ (WriterCounts ins locks (j + 1 ) i k counts ) ”
  &&  “ ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0) ”
  &&  (((( &( "writers" ) ) + (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "writers" ) ) ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) 0 (k + 1 ) counts )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
.

Definition solver_partial_solve_wit_11 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH4 : ((Znth i locks 0) = 0)) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins )) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH14 : (n = ((@Zlength (@list Z)) (ins)))) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH23 : (DirectLockScan ins locks (j + 1 ) i )) (PreH24 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH25 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.full ( &( "writers" ) ) (k + 1 ) ((@replace_Znth Z) (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k) ”
  &&  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0) ”
  &&  “ ((Znth i locks 0) = 0) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (DeadCellsBefore ins locks k (j + 1 ) dead ) ”
  &&  “ (DirectLockScan ins locks (j + 1 ) i ) ”
  &&  “ (WriterCounts ins locks (j + 1 ) i k counts ) ”
  &&  “ ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0) ”
  &&  (((( &( "first" ) ) + (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) * sizeof(INT)))) # Int  |-> (Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 1 ) firsts 0))
  **  (IntArray.missing_i ( &( "first" ) ) ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) 1 (k + 1 ) firsts )
  **  (IntArray.full ( &( "writers" ) ) (k + 1 ) ((@replace_Znth Z) (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
.

Definition solver_partial_solve_wit_12 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 1 ) firsts 0) < 0)) (PreH2 : (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))) (PreH3 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k)) (PreH4 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0)) (PreH5 : ((Znth i locks 0) = 0)) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins )) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH15 : (n = ((@Zlength (@list Z)) (ins)))) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH17 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH18 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1 ) dead )) (PreH24 : (DirectLockScan ins locks (j + 1 ) i )) (PreH25 : (WriterCounts ins locks (j + 1 ) i k counts )) (PreH26 : ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0)),
  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.full ( &( "writers" ) ) (k + 1 ) ((@replace_Znth Z) (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 1 ) firsts 0) < 0) ”
  &&  “ (1 <= ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <= k) ”
  &&  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) <> 0) ”
  &&  “ ((Znth i locks 0) = 0) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (DeadCellsBefore ins locks k (j + 1 ) dead ) ”
  &&  “ (DirectLockScan ins locks (j + 1 ) i ) ”
  &&  “ (WriterCounts ins locks (j + 1 ) i k counts ) ”
  &&  “ ((Znth ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) dead 0) = 0) ”
  &&  (((( &( "first" ) ) + (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "first" ) ) ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) 1 (k + 1 ) firsts )
  **  (IntArray.full ( &( "writers" ) ) (k + 1 ) ((@replace_Znth Z) (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0))) (((Znth (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) - 0 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
.

Definition solver_partial_solve_wit_13 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1 ))) (PreH18 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (c <= k) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= (k + 1 )) ”
  &&  “ (WriterCounts ins locks (j + 1 ) n k counts ) ”
  &&  “ (CellMarksPrefix ins locks counts k (j + 1 ) c dead ) ”
  &&  “ (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 ) ”
  &&  (((( &( "writers" ) ) + (c * sizeof(INT)))) # Int  |-> (Znth (c - 0 ) counts 0))
  **  (IntArray.missing_i ( &( "writers" ) ) c 0 (k + 1 ) counts )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
.

Definition solver_partial_solve_wit_14 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (c - 0 ) counts 0) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1 ))) (PreH19 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1 ) c dead )) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 )),
  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((Znth (c - 0 ) counts 0) >= 2) ”
  &&  “ (c <= k) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= (k + 1 )) ”
  &&  “ (WriterCounts ins locks (j + 1 ) n k counts ) ”
  &&  “ (CellMarksPrefix ins locks counts k (j + 1 ) c dead ) ”
  &&  “ (CollisionClosurePrefix ins locks counts (j + 1 ) c 0 ) ”
  &&  (((( &( "cell_locked" ) ) + (c * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "cell_locked" ) ) c 0 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
.

Definition solver_partial_solve_wit_15 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH10 : (n = ((@Zlength (@list Z)) (ins)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= k)) (PreH18 : (2 <= (Znth c counts 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH22 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH23 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= k) ”
  &&  “ (2 <= (Znth c counts 0)) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (WriterCounts ins locks (j + 1 ) n k counts ) ”
  &&  “ (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead ) ”
  &&  “ (CollisionClosurePrefix ins locks counts (j + 1 ) c i ) ”
  &&  (((lock + (i * sizeof(INT)))) # Int  |-> (Znth i locks 0))
  **  (IntArray.missing_i lock i 0 n locks )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
.

Definition solver_partial_solve_wit_16 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i locks 0) = 0)) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH11 : (n = ((@Zlength (@list Z)) (ins)))) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH13 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (2 <= (Znth c counts 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH23 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH24 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (IntArray.full lock n locks )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ ((Znth i locks 0) = 0) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= k) ”
  &&  “ (2 <= (Znth c counts 0)) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (WriterCounts ins locks (j + 1 ) n k counts ) ”
  &&  “ (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead ) ”
  &&  “ (CollisionClosurePrefix ins locks counts (j + 1 ) c i ) ”
  &&  ((((x + (i * (105 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)))
  **  (IntArray.missing_i (x + (i * (105 * sizeof(INT)))) j 0 105 (Znth i xrows inhabitant) )
  **  (IntArray2.missing_i x i 0 n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
.

Definition solver_partial_solve_wit_17 :=
forall (ins: (@list (@list Z))) (xrows: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (x: Z) (lock: Z) (locks: (@list Z)) (dead: (@list Z)) (counts: (@list Z)) (firsts: (@list Z)) (j: Z) (c: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = c)) (PreH2 : ((Znth i locks 0) = 0)) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins )) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k)))) (PreH12 : (n = ((@Zlength (@list Z)) (ins)))) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (xrows)) = n)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant))))) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1 ) n k counts )) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead )) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1 ) c i )),
  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n locks )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
|--
  “ (((@Znth Z) (j) ((Znth i xrows inhabitant)) (0)) = c) ”
  &&  “ ((Znth i locks 0) = 0) ”
  &&  “ (i < n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (n * m ))) -> ((0 <= (Znth q ((@concat Z) (ins)) 0)) /\ ((Znth q ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((((@Zlength Z) ((Znth r xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth r xrows inhabitant))) = (Znth r ins inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= k) ”
  &&  “ (2 <= (Znth c counts 0)) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (WriterCounts ins locks (j + 1 ) n k counts ) ”
  &&  “ (CellMarksPrefix ins locks counts k (j + 1 ) (c + 1 ) dead ) ”
  &&  “ (CollisionClosurePrefix ins locks counts (j + 1 ) c i ) ”
  &&  (((lock + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i lock i 0 n locks )
  **  (IntArray2.full x n 105 xrows )
  **  (IntArray.full ( &( "cell_locked" ) ) 105 dead )
  **  (IntArray.seg ( &( "writers" ) ) 0 (k + 1 ) counts )
  **  (IntArray.undef_seg ( &( "writers" ) ) (k + 1 ) 105 )
  **  (IntArray.undef_seg ( &( "first" ) ) 0 1 )
  **  (IntArray.seg ( &( "first" ) ) 1 (k + 1 ) firsts )
  **  (IntArray.undef_seg ( &( "first" ) ) (k + 1 ) 105 )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.
Include array2_char_Strategy_Correct.
Include array2_ext_Strategy_Correct.

Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Axiom proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Axiom proof_of_solver_safety_wit_9 : solver_safety_wit_9.
Axiom proof_of_solver_safety_wit_10 : solver_safety_wit_10.
Axiom proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Axiom proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Axiom proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Axiom proof_of_solver_safety_wit_14 : solver_safety_wit_14.
Axiom proof_of_solver_safety_wit_15 : solver_safety_wit_15.
Axiom proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Axiom proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Axiom proof_of_solver_safety_wit_18 : solver_safety_wit_18.
Axiom proof_of_solver_safety_wit_19 : solver_safety_wit_19.
Axiom proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Axiom proof_of_solver_safety_wit_21 : solver_safety_wit_21.
Axiom proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Axiom proof_of_solver_safety_wit_23 : solver_safety_wit_23.
Axiom proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Axiom proof_of_solver_safety_wit_25 : solver_safety_wit_25.
Axiom proof_of_solver_safety_wit_26 : solver_safety_wit_26.
Axiom proof_of_solver_safety_wit_27 : solver_safety_wit_27.
Axiom proof_of_solver_safety_wit_28 : solver_safety_wit_28.
Axiom proof_of_solver_safety_wit_29 : solver_safety_wit_29.
Axiom proof_of_solver_safety_wit_30 : solver_safety_wit_30.
Axiom proof_of_solver_safety_wit_31 : solver_safety_wit_31.
Axiom proof_of_solver_safety_wit_32 : solver_safety_wit_32.
Axiom proof_of_solver_safety_wit_33 : solver_safety_wit_33.
Axiom proof_of_solver_safety_wit_34 : solver_safety_wit_34.
Axiom proof_of_solver_safety_wit_35 : solver_safety_wit_35.
Axiom proof_of_solver_safety_wit_36 : solver_safety_wit_36.
Axiom proof_of_solver_safety_wit_37 : solver_safety_wit_37.
Axiom proof_of_solver_safety_wit_38 : solver_safety_wit_38.
Axiom proof_of_solver_safety_wit_39 : solver_safety_wit_39.
Axiom proof_of_solver_safety_wit_40 : solver_safety_wit_40.
Axiom proof_of_solver_safety_wit_41 : solver_safety_wit_41.
Axiom proof_of_solver_safety_wit_42 : solver_safety_wit_42.
Axiom proof_of_solver_safety_wit_43 : solver_safety_wit_43.
Axiom proof_of_solver_safety_wit_44 : solver_safety_wit_44.
Axiom proof_of_solver_safety_wit_45 : solver_safety_wit_45.
Axiom proof_of_solver_safety_wit_46 : solver_safety_wit_46.
Axiom proof_of_solver_safety_wit_47 : solver_safety_wit_47.
Axiom proof_of_solver_safety_wit_48 : solver_safety_wit_48.
Axiom proof_of_solver_safety_wit_49 : solver_safety_wit_49.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Axiom proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Axiom proof_of_solver_entail_wit_10_3 : solver_entail_wit_10_3.
Axiom proof_of_solver_entail_wit_10_4 : solver_entail_wit_10_4.
Axiom proof_of_solver_entail_wit_10_5 : solver_entail_wit_10_5.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Axiom proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1.
Axiom proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2.
Axiom proof_of_solver_entail_wit_13_3 : solver_entail_wit_13_3.
Axiom proof_of_solver_entail_wit_14 : solver_entail_wit_14.
Axiom proof_of_solver_entail_wit_15_1 : solver_entail_wit_15_1.
Axiom proof_of_solver_entail_wit_15_2 : solver_entail_wit_15_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.
Axiom proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10.
Axiom proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11.
Axiom proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12.
Axiom proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13.
Axiom proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14.
Axiom proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15.
Axiom proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16.
Axiom proof_of_solver_partial_solve_wit_17 : solver_partial_solve_wit_17.

End VC_Correct.
