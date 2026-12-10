From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i64;  * i64; i32], i64)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (caves: (@list (@list Z))),
ALL (requirements: (@list Z)),
ALL (gains: (@list Z)),
HoareFun ([ * i64;  * i64; i32], i64)%ctype
  (fun '((_ as req), ((_ as gain), (_ as n))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 < ((@Zlength Z) ((Znth i caves inhabitant)))) /\ (((@Zlength Z) ((Znth i caves inhabitant))) <= 100000))) ”
  &&  “ (((@Zlength Z) ((concat (caves)))) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) ((concat (caves)))))) -> ((1 <= (Znth k (concat (caves)) 0)) /\ ((Znth k (concat (caves)) 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength (@list Z)) (caves))) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (CaveSummaryBridge caves requirements gains ) ”
  &&  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )))
  (fun '((_ as req), ((_ as gain), (_ as n))) retval =>
  (EX (req_after: (@list Z))  (gain_after: (@list Z)) ,
  “ (Spec caves retval ) ”
  &&  “ (((@Zlength Z) (req_after)) = n) ”
  &&  “ (((@Zlength Z) (gain_after)) = n) ”
  &&  (Int64Array.full req n req_after )
  **  (Int64Array.full gain n gain_after )))
  F.
End solver.
Module sort_caves.
Definition default : naive_C_Rules.Spec ([ * i64;  * i64; i32], void)%ctype :=
  fun F =>
ALL (requirements: (@list Z)),
ALL (gains: (@list Z)),
HoareFun ([ * i64;  * i64; i32], void)%ctype
  (fun '((_ as req), ((_ as gain), (_ as n))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )))
  (fun '((_ as req), ((_ as gain), (_ as n))) (_ : unit) =>
  (EX (requirements_after: (@list Z))  (gains_after: (@list Z)) ,
  “ (((@Zlength Z) (requirements_after)) = n) ”
  &&  “ (((@Zlength Z) (gains_after)) = n) ”
  &&  “ (ParallelPermutation requirements gains requirements_after gains_after ) ”
  &&  “ (increasing requirements_after ) ”
  &&  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )))
  F.
End sort_caves.
Module sift_caves.
Definition default : naive_C_Rules.Spec ([ * i64;  * i64; i32; i32], void)%ctype :=
  fun F =>
ALL (requirements: (@list Z)),
ALL (gains: (@list Z)),
ALL (n: Z),
HoareFun ([ * i64;  * i64; i32; i32], void)%ctype
  (fun '((_ as req), ((_ as gain), ((_ as root), (_ as hi)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (HeapOrderedExceptAtFrom requirements root hi root ) ”
  &&  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )))
  (fun '((_ as req), ((_ as gain), ((_ as root), (_ as hi)))) (_ : unit) =>
  (EX (requirements_after: (@list Z))  (gains_after: (@list Z)) ,
  “ (((@Zlength Z) (requirements_after)) = n) ”
  &&  “ (((@Zlength Z) (gains_after)) = n) ”
  &&  “ (ParallelPermutation requirements gains requirements_after gains_after ) ”
  &&  “ (HeapParentsFrom requirements_after root hi ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_after)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_after)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )))
  F.
End sift_caves.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module sort_caves.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_caves" ) ) Specs.sort_caves.default.
End sort_caves.
Module sift_caves.
Definition default : Assertion :=
  func_ptr_spec ( &( "sift_caves" ) ) Specs.sift_caves.default.
End sift_caves.
End FnPtrSpec.

(*----- Function sift_caves -----*)

Definition sift_caves_safety_wit_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements_now)) = n)) (PreH4 : (((@Zlength Z) (gains_now)) = n)) (PreH5 : (0 <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 <= hi)) (PreH8 : (hi < n)) (PreH9 : (0 <= ((2 * root_2 ) + 1 ))) (PreH10 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH13 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH14 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * root_2 ) + 1 )) ”
.

Definition sift_caves_safety_wit_2 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements_now)) = n)) (PreH4 : (((@Zlength Z) (gains_now)) = n)) (PreH5 : (0 <= root)) (PreH6 : (root <= root)) (PreH7 : (root <= hi)) (PreH8 : (hi < n)) (PreH9 : (0 <= ((2 * root ) + 1 ))) (PreH10 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH13 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (((2 * root ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * root ) + 1 )) ”
.

Definition sift_caves_safety_wit_3 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements_now)) = n)) (PreH4 : (((@Zlength Z) (gains_now)) = n)) (PreH5 : (0 <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 <= hi)) (PreH8 : (hi < n)) (PreH9 : (0 <= ((2 * root_2 ) + 1 ))) (PreH10 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH13 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH14 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((2 * root_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * root_2 )) ”
.

Definition sift_caves_safety_wit_4 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements_now)) = n)) (PreH4 : (((@Zlength Z) (gains_now)) = n)) (PreH5 : (0 <= root)) (PreH6 : (root <= root)) (PreH7 : (root <= hi)) (PreH8 : (hi < n)) (PreH9 : (0 <= ((2 * root ) + 1 ))) (PreH10 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH13 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((2 * root ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * root )) ”
.

Definition sift_caves_safety_wit_5 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements_now)) = n)) (PreH4 : (((@Zlength Z) (gains_now)) = n)) (PreH5 : (0 <= root)) (PreH6 : (root <= root)) (PreH7 : (root <= hi)) (PreH8 : (hi < n)) (PreH9 : (0 <= ((2 * root ) + 1 ))) (PreH10 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH13 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sift_caves_safety_wit_6 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements_now)) = n)) (PreH4 : (((@Zlength Z) (gains_now)) = n)) (PreH5 : (0 <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 <= hi)) (PreH8 : (hi < n)) (PreH9 : (0 <= ((2 * root_2 ) + 1 ))) (PreH10 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH13 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH14 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sift_caves_safety_wit_7 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements_now)) = n)) (PreH4 : (((@Zlength Z) (gains_now)) = n)) (PreH5 : (0 <= root)) (PreH6 : (root <= root)) (PreH7 : (root <= hi)) (PreH8 : (hi < n)) (PreH9 : (0 <= ((2 * root ) + 1 ))) (PreH10 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH13 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_caves_safety_wit_8 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements_now)) = n)) (PreH4 : (((@Zlength Z) (gains_now)) = n)) (PreH5 : (0 <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 <= hi)) (PreH8 : (hi < n)) (PreH9 : (0 <= ((2 * root_2 ) + 1 ))) (PreH10 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH13 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH14 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_caves_safety_wit_9 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : (((2 * root ) + 1 ) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root ) + 1 ))) (PreH11 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (((2 * root ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * root ) + 1 )) ”
.

Definition sift_caves_safety_wit_10 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : (((2 * root ) + 1 ) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root ) + 1 ))) (PreH11 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((2 * root ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * root )) ”
.

Definition sift_caves_safety_wit_11 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : (((2 * root ) + 1 ) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root ) + 1 ))) (PreH11 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sift_caves_safety_wit_12 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : (((2 * root ) + 1 ) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root ) + 1 ))) (PreH11 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_caves_safety_wit_13 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root_2 ) + 1 ))) (PreH11 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH14 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH15 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * root_2 ) + 1 )) ”
.

Definition sift_caves_safety_wit_14 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root_2 ) + 1 ))) (PreH11 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH14 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH15 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((2 * root_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * root_2 )) ”
.

Definition sift_caves_safety_wit_15 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root_2 ) + 1 ))) (PreH11 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH14 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH15 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sift_caves_safety_wit_16 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root_2 ) + 1 ))) (PreH11 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH14 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH15 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_caves_safety_wit_17 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root_2 ) + 1 ))) (PreH11 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH14 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH15 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((2 * root_2 ) + 1 ) + 1 )) ”
.

Definition sift_caves_safety_wit_18 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : (((2 * root ) + 1 ) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root ) + 1 ))) (PreH11 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "child" ) )) # Int  |-> ((2 * root ) + 1 ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((((2 * root ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((2 * root ) + 1 ) + 1 )) ”
.

Definition sift_caves_safety_wit_19 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : (((2 * root ) + 1 ) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root ) + 1 ))) (PreH11 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "child" ) )) # Int  |-> ((2 * root ) + 1 ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_caves_safety_wit_20 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root_2 ) + 1 ))) (PreH11 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH14 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH15 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_caves_safety_wit_21 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : ((((2 * root ) + 1 ) + 1 ) <= hi)) (PreH2 : (((2 * root ) + 1 ) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root)) (PreH9 : (root <= hi)) (PreH10 : (hi < n)) (PreH11 : (0 <= ((2 * root ) + 1 ))) (PreH12 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root ) + 1 ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full gain n gains_now )
|--
  “ ((((2 * root ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((2 * root ) + 1 ) + 1 )) ”
.

Definition sift_caves_safety_wit_22 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) <= hi)) (PreH2 : (((2 * root_2 ) + 1 ) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= hi)) (PreH10 : (hi < n)) (PreH11 : (0 <= ((2 * root_2 ) + 1 ))) (PreH12 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH15 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH16 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH18 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full gain n gains_now )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((2 * root_2 ) + 1 ) + 1 )) ”
.

Definition sift_caves_safety_wit_23 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) <= hi)) (PreH2 : (((2 * root_2 ) + 1 ) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= hi)) (PreH10 : (hi < n)) (PreH11 : (0 <= ((2 * root_2 ) + 1 ))) (PreH12 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH15 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH16 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH18 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_caves_safety_wit_24 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : ((((2 * root ) + 1 ) + 1 ) <= hi)) (PreH2 : (((2 * root ) + 1 ) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root)) (PreH9 : (root <= hi)) (PreH10 : (hi < n)) (PreH11 : (0 <= ((2 * root ) + 1 ))) (PreH12 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root ) + 1 ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_caves_safety_wit_25 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : ((Znth ((2 * root ) + 1 ) requirements_now 0) < (Znth (((2 * root ) + 1 ) + 1 ) requirements_now 0))) (PreH2 : ((((2 * root ) + 1 ) + 1 ) <= hi)) (PreH3 : (((2 * root ) + 1 ) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root)) (PreH10 : (root <= hi)) (PreH11 : (hi < n)) (PreH12 : (0 <= ((2 * root ) + 1 ))) (PreH13 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root ) + 1 ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full gain n gains_now )
|--
  “ ((((2 * root ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((2 * root ) + 1 ) + 1 )) ”
.

Definition sift_caves_safety_wit_26 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : ((Znth ((2 * root ) + 1 ) requirements_now 0) < (Znth (((2 * root ) + 1 ) + 1 ) requirements_now 0))) (PreH2 : ((((2 * root ) + 1 ) + 1 ) <= hi)) (PreH3 : (((2 * root ) + 1 ) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root)) (PreH10 : (root <= hi)) (PreH11 : (hi < n)) (PreH12 : (0 <= ((2 * root ) + 1 ))) (PreH13 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root ) + 1 ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_caves_safety_wit_27 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) requirements_now 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) <= hi)) (PreH3 : (((2 * root_2 ) + 1 ) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= hi)) (PreH11 : (hi < n)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH17 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH18 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH19 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full gain n gains_now )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((2 * root_2 ) + 1 ) + 1 )) ”
.

Definition sift_caves_safety_wit_28 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) requirements_now 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) <= hi)) (PreH3 : (((2 * root_2 ) + 1 ) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= hi)) (PreH11 : (hi < n)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH17 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH18 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH19 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_caves_entail_wit_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)) (PreH5 : (0 <= root)) (PreH6 : (root <= hi)) (PreH7 : (hi < n)) (PreH8 : (HeapOrderedExceptAtFrom requirements root hi root )),
  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )
|--
  (EX (requirements_now: (@list Z))  (gains_now: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root ) + 1 )) ”
  &&  “ (((2 * root ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now ))
  ||
  (EX (requirements_now: (@list Z))  (gains_now: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root ) + 1 )) ”
  &&  “ (((2 * root ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root ) ”
  &&  “ ((((2 * root ) + 1 ) <= hi) -> ((Znth ((2 * root ) + 1 ) requirements_now 0) <= (Znth ((root - 1 ) ÷ 2 ) requirements_now 0))) ”
  &&  “ ((((2 * root ) + 2 ) <= hi) -> ((Znth ((2 * root ) + 2 ) requirements_now 0) <= (Znth ((root - 1 ) ÷ 2 ) requirements_now 0))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now ))
.

Definition sift_caves_entail_wit_2_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : ((Znth ((2 * root ) + 1 ) requirements_now 0) < (Znth (((2 * root ) + 1 ) + 1 ) requirements_now 0))) (PreH2 : ((((2 * root ) + 1 ) + 1 ) <= hi)) (PreH3 : (((2 * root ) + 1 ) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root)) (PreH10 : (root <= hi)) (PreH11 : (hi < n)) (PreH12 : (0 <= ((2 * root ) + 1 ))) (PreH13 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= (((2 * root ) + 1 ) + 1 )) ”
  &&  “ ((((2 * root ) + 1 ) + 1 ) <= hi) ”
  &&  “ (SelectedLargerChild requirements_now_2 root hi (((2 * root ) + 1 ) + 1 ) ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
  ||
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= (((2 * root ) + 1 ) + 1 )) ”
  &&  “ ((((2 * root ) + 1 ) + 1 ) <= hi) ”
  &&  “ (SelectedLargerChild requirements_now_2 root hi (((2 * root ) + 1 ) + 1 ) ) ”
  &&  “ ((Znth (((2 * root ) + 1 ) + 1 ) requirements_now_2 0) <= (Znth ((root - 1 ) ÷ 2 ) requirements_now_2 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
.

Definition sift_caves_entail_wit_2_2 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) < (Znth (((2 * root_2 ) + 1 ) + 1 ) requirements_now 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) <= hi)) (PreH3 : (((2 * root_2 ) + 1 ) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= hi)) (PreH11 : (hi < n)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH17 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH18 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH19 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full gain n gains_now )
|--
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= (((2 * root_2 ) + 1 ) + 1 )) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) <= hi) ”
  &&  “ (SelectedLargerChild requirements_now_2 root hi (((2 * root_2 ) + 1 ) + 1 ) ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
  ||
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z))  (root_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_3) ”
  &&  “ (root_3 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= (((2 * root_2 ) + 1 ) + 1 )) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) <= hi) ”
  &&  “ (SelectedLargerChild requirements_now_2 root_3 hi (((2 * root_2 ) + 1 ) + 1 ) ) ”
  &&  “ ((Znth (((2 * root_2 ) + 1 ) + 1 ) requirements_now_2 0) <= (Znth ((root_3 - 1 ) ÷ 2 ) requirements_now_2 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root_3 ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int  |-> root_3)
  **  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
.

Definition sift_caves_entail_wit_2_3 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) > hi)) (PreH2 : (((2 * root_2 ) + 1 ) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= hi)) (PreH10 : (hi < n)) (PreH11 : (0 <= ((2 * root_2 ) + 1 ))) (PreH12 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH15 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH16 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH18 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= hi) ”
  &&  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root_2 ) + 1 ) ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
  ||
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z))  (root_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_3) ”
  &&  “ (root_3 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= hi) ”
  &&  “ (SelectedLargerChild requirements_now_2 root_3 hi ((2 * root_2 ) + 1 ) ) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) requirements_now_2 0) <= (Znth ((root_3 - 1 ) ÷ 2 ) requirements_now_2 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root_3 ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int  |-> root_3)
  **  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
.

Definition sift_caves_entail_wit_2_4 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : ((((2 * root ) + 1 ) + 1 ) > hi)) (PreH2 : (((2 * root ) + 1 ) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root)) (PreH9 : (root <= hi)) (PreH10 : (hi < n)) (PreH11 : (0 <= ((2 * root ) + 1 ))) (PreH12 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root ) + 1 )) ”
  &&  “ (((2 * root ) + 1 ) <= hi) ”
  &&  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root ) + 1 ) ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
  ||
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root ) + 1 )) ”
  &&  “ (((2 * root ) + 1 ) <= hi) ”
  &&  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root ) + 1 ) ) ”
  &&  “ ((Znth ((2 * root ) + 1 ) requirements_now_2 0) <= (Znth ((root - 1 ) ÷ 2 ) requirements_now_2 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
.

Definition sift_caves_entail_wit_2_5 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : ((Znth ((2 * root ) + 1 ) requirements_now 0) >= (Znth (((2 * root ) + 1 ) + 1 ) requirements_now 0))) (PreH2 : ((((2 * root ) + 1 ) + 1 ) <= hi)) (PreH3 : (((2 * root ) + 1 ) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root)) (PreH10 : (root <= hi)) (PreH11 : (hi < n)) (PreH12 : (0 <= ((2 * root ) + 1 ))) (PreH13 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root ) + 1 )) ”
  &&  “ (((2 * root ) + 1 ) <= hi) ”
  &&  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root ) + 1 ) ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
  ||
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root ) + 1 )) ”
  &&  “ (((2 * root ) + 1 ) <= hi) ”
  &&  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root ) + 1 ) ) ”
  &&  “ ((Znth ((2 * root ) + 1 ) requirements_now_2 0) <= (Znth ((root - 1 ) ÷ 2 ) requirements_now_2 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
.

Definition sift_caves_entail_wit_2_6 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) >= (Znth (((2 * root_2 ) + 1 ) + 1 ) requirements_now 0))) (PreH2 : ((((2 * root_2 ) + 1 ) + 1 ) <= hi)) (PreH3 : (((2 * root_2 ) + 1 ) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= hi)) (PreH11 : (hi < n)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH17 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH18 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH19 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (Int64Array.full gain n gains_now )
|--
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= hi) ”
  &&  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root_2 ) + 1 ) ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
  ||
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z))  (root_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_3) ”
  &&  “ (root_3 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= hi) ”
  &&  “ (SelectedLargerChild requirements_now_2 root_3 hi ((2 * root_2 ) + 1 ) ) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) requirements_now_2 0) <= (Znth ((root_3 - 1 ) ÷ 2 ) requirements_now_2 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root_3 ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int  |-> root_3)
  **  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
.

Definition sift_caves_entail_wit_3_1 :=
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full gain n ((@replace_Znth Z) (child) ((Znth root gains_now 0)) (((@replace_Znth Z) (root) ((Znth child gains_now 0)) (gains_now)))) )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) )
  **  ((( &( "t" ) )) # Int64  |-> (Znth root gains_now 0))
  **  ((( &( "child" ) )) # Int  |-> child)
|--
  EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z))  (child_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root < child_2) ”
  &&  “ (child_2 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi child_2 ) ”
  &&  “ ((((2 * child_2 ) + 1 ) <= hi) -> ((Znth ((2 * child_2 ) + 1 ) requirements_now_2 0) <= (Znth ((child_2 - 1 ) ÷ 2 ) requirements_now_2 0))) ”
  &&  “ ((((2 * child_2 ) + 2 ) <= hi) -> ((Znth ((2 * child_2 ) + 2 ) requirements_now_2 0) <= (Znth ((child_2 - 1 ) ÷ 2 ) requirements_now_2 0))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  ((( &( "child" ) )) # Int  |-> child_2)
  **  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 )
  **  ((( &( "t" ) )) # Int64  |->_)
) \/
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  TT && emp 
|--
  “ (((@sublist Z) ((hi + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root gains_now 0)) (((@replace_Znth Z) (root) ((Znth child gains_now 0)) (gains_now)))))) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))))) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ ((((2 * child ) + 2 ) <= hi) -> ((Znth ((2 * child ) + 2 ) ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) 0) <= (Znth ((child - 1 ) ÷ 2 ) ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) 0))) ”
  &&  “ ((((2 * child ) + 1 ) <= hi) -> ((Znth ((2 * child ) + 1 ) ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) 0) <= (Znth ((child - 1 ) ÷ 2 ) ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) 0))) ”
  &&  “ (HeapOrderedExceptAtFrom ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) root hi child ) ”
  &&  “ (ParallelPermutation requirements gains ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) ((@replace_Znth Z) (child) ((Znth root gains_now 0)) (((@replace_Znth Z) (root) ((Znth child gains_now 0)) (gains_now)))) ) ”
  &&  “ (root < child) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root gains_now 0)) (((@replace_Znth Z) (root) ((Znth child gains_now 0)) (gains_now)))))) = n) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))))) = n) ”
  &&  emp
).

Definition sift_caves_entail_wit_3_1_split_goal_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (((@sublist Z) ((hi + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root gains_now 0)) (((@replace_Znth Z) (root) ((Znth child gains_now 0)) (gains_now)))))) = ((@sublist Z) ((hi + 1 )) (n) (gains)))
.

Definition sift_caves_entail_wit_3_1_split_goal_2 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (((@sublist Z) ((hi + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))))) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))
.

Definition sift_caves_entail_wit_3_1_split_goal_3 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((((2 * child ) + 2 ) <= hi) -> ((Znth ((2 * child ) + 2 ) ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) 0) <= (Znth ((child - 1 ) ÷ 2 ) ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) 0)))
.

Definition sift_caves_entail_wit_3_1_split_goal_4 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((((2 * child ) + 1 ) <= hi) -> ((Znth ((2 * child ) + 1 ) ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) 0) <= (Znth ((child - 1 ) ÷ 2 ) ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) 0)))
.

Definition sift_caves_entail_wit_3_1_split_goal_5 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (HeapOrderedExceptAtFrom ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) root hi child )
.

Definition sift_caves_entail_wit_3_1_split_goal_6 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (ParallelPermutation requirements gains ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) ((@replace_Znth Z) (child) ((Znth root gains_now 0)) (((@replace_Znth Z) (root) ((Znth child gains_now 0)) (gains_now)))) )
.

Definition sift_caves_entail_wit_3_1_split_goal_7 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (root < child)
.

Definition sift_caves_entail_wit_3_1_split_goal_8 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root gains_now 0)) (((@replace_Znth Z) (root) ((Znth child gains_now 0)) (gains_now)))))) = n)
.

Definition sift_caves_entail_wit_3_1_split_goal_9 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))))) = n)
.

Definition sift_caves_entail_wit_3_2 :=
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full gain n ((@replace_Znth Z) (child) ((Znth root_2 gains_now 0)) (((@replace_Znth Z) (root_2) ((Znth child gains_now 0)) (gains_now)))) )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) )
  **  ((( &( "t" ) )) # Int64  |-> (Znth root_2 gains_now 0))
  **  ((( &( "child" ) )) # Int  |-> child)
|--
  EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z))  (child_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < child_2) ”
  &&  “ (child_2 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi child_2 ) ”
  &&  “ ((((2 * child_2 ) + 1 ) <= hi) -> ((Znth ((2 * child_2 ) + 1 ) requirements_now_2 0) <= (Znth ((child_2 - 1 ) ÷ 2 ) requirements_now_2 0))) ”
  &&  “ ((((2 * child_2 ) + 2 ) <= hi) -> ((Znth ((2 * child_2 ) + 2 ) requirements_now_2 0) <= (Znth ((child_2 - 1 ) ÷ 2 ) requirements_now_2 0))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  ((( &( "child" ) )) # Int  |-> child_2)
  **  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 )
  **  ((( &( "t" ) )) # Int64  |->_)
) \/
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  TT && emp 
|--
  “ (((@sublist Z) ((hi + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root_2 gains_now 0)) (((@replace_Znth Z) (root_2) ((Znth child gains_now 0)) (gains_now)))))) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))))) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ ((((2 * child ) + 2 ) <= hi) -> ((Znth ((2 * child ) + 2 ) ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) 0) <= (Znth ((child - 1 ) ÷ 2 ) ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) 0))) ”
  &&  “ ((((2 * child ) + 1 ) <= hi) -> ((Znth ((2 * child ) + 1 ) ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) 0) <= (Znth ((child - 1 ) ÷ 2 ) ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) 0))) ”
  &&  “ (HeapOrderedExceptAtFrom ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) root hi child ) ”
  &&  “ (ParallelPermutation requirements gains ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) ((@replace_Znth Z) (child) ((Znth root_2 gains_now 0)) (((@replace_Znth Z) (root_2) ((Znth child gains_now 0)) (gains_now)))) ) ”
  &&  “ (root_2 < child) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root_2 gains_now 0)) (((@replace_Znth Z) (root_2) ((Znth child gains_now 0)) (gains_now)))))) = n) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))))) = n) ”
  &&  emp
).

Definition sift_caves_entail_wit_3_2_split_goal_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (((@sublist Z) ((hi + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root_2 gains_now 0)) (((@replace_Znth Z) (root_2) ((Znth child gains_now 0)) (gains_now)))))) = ((@sublist Z) ((hi + 1 )) (n) (gains)))
.

Definition sift_caves_entail_wit_3_2_split_goal_2 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (((@sublist Z) ((hi + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))))) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))
.

Definition sift_caves_entail_wit_3_2_split_goal_3 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((((2 * child ) + 2 ) <= hi) -> ((Znth ((2 * child ) + 2 ) ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) 0) <= (Znth ((child - 1 ) ÷ 2 ) ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) 0)))
.

Definition sift_caves_entail_wit_3_2_split_goal_4 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((((2 * child ) + 1 ) <= hi) -> ((Znth ((2 * child ) + 1 ) ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) 0) <= (Znth ((child - 1 ) ÷ 2 ) ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) 0)))
.

Definition sift_caves_entail_wit_3_2_split_goal_5 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (HeapOrderedExceptAtFrom ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) root hi child )
.

Definition sift_caves_entail_wit_3_2_split_goal_6 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (ParallelPermutation requirements gains ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) ((@replace_Znth Z) (child) ((Znth root_2 gains_now 0)) (((@replace_Znth Z) (root_2) ((Znth child gains_now 0)) (gains_now)))) )
.

Definition sift_caves_entail_wit_3_2_split_goal_7 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (root_2 < child)
.

Definition sift_caves_entail_wit_3_2_split_goal_8 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root_2 gains_now 0)) (((@replace_Znth Z) (root_2) ((Znth child gains_now 0)) (gains_now)))))) = n)
.

Definition sift_caves_entail_wit_3_2_split_goal_9 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))))) = n)
.

Definition sift_caves_entail_wit_4_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements_now)) = n)) (PreH4 : (((@Zlength Z) (gains_now)) = n)) (PreH5 : (0 <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 < root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH11 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH12 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH13 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root ) + 1 )) ”
  &&  “ (((2 * root ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
  ||
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root ) + 1 )) ”
  &&  “ (((2 * root ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root ) ”
  &&  “ ((((2 * root ) + 1 ) <= hi) -> ((Znth ((2 * root ) + 1 ) requirements_now_2 0) <= (Znth ((root - 1 ) ÷ 2 ) requirements_now_2 0))) ”
  &&  “ ((((2 * root ) + 2 ) <= hi) -> ((Znth ((2 * root ) + 2 ) requirements_now_2 0) <= (Znth ((root - 1 ) ÷ 2 ) requirements_now_2 0))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
.

Definition sift_caves_entail_wit_4_2 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements_now)) = n)) (PreH4 : (((@Zlength Z) (gains_now)) = n)) (PreH5 : (0 <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 < child)) (PreH8 : (child <= hi)) (PreH9 : (hi < n)) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH11 : (HeapOrderedExceptAtFrom requirements_now root hi child )) (PreH12 : ((((2 * child ) + 1 ) <= hi) -> ((Znth ((2 * child ) + 1 ) requirements_now 0) <= (Znth ((child - 1 ) ÷ 2 ) requirements_now 0)))) (PreH13 : ((((2 * child ) + 2 ) <= hi) -> ((Znth ((2 * child ) + 2 ) requirements_now 0) <= (Znth ((child - 1 ) ÷ 2 ) requirements_now 0)))) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  ((( &( "root" ) )) # Int  |-> child)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root ) + 1 )) ”
  &&  “ (((2 * root ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
  ||
  (EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z))  (root_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_3) ”
  &&  “ (root_3 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root_3 ) + 1 )) ”
  &&  “ (((2 * root_3 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root_3 ) ”
  &&  “ ((((2 * root_3 ) + 1 ) <= hi) -> ((Znth ((2 * root_3 ) + 1 ) requirements_now_2 0) <= (Znth ((root_3 - 1 ) ÷ 2 ) requirements_now_2 0))) ”
  &&  “ ((((2 * root_3 ) + 2 ) <= hi) -> ((Znth ((2 * root_3 ) + 2 ) requirements_now_2 0) <= (Znth ((root_3 - 1 ) ÷ 2 ) requirements_now_2 0))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now_2)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int  |-> root_3)
  **  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 ))
.

Definition sift_caves_return_wit_1 :=
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) >= (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  EX (requirements_after: (@list Z))  (gains_after: (@list Z)) ,
  “ (((@Zlength Z) (requirements_after)) = n) ”
  &&  “ (((@Zlength Z) (gains_after)) = n) ”
  &&  “ (ParallelPermutation requirements gains requirements_after gains_after ) ”
  &&  “ (HeapParentsFrom requirements_after root hi ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_after)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_after)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
) \/
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) >= (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  TT && emp 
|--
  “ (HeapParentsFrom requirements_now root hi ) ”
  &&  emp
).

Definition sift_caves_return_wit_1_split_goal_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) >= (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (HeapParentsFrom requirements_now root hi )
.

Definition sift_caves_return_wit_2 :=
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) >= (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  EX (requirements_after: (@list Z))  (gains_after: (@list Z)) ,
  “ (((@Zlength Z) (requirements_after)) = n) ”
  &&  “ (((@Zlength Z) (gains_after)) = n) ”
  &&  “ (ParallelPermutation requirements gains requirements_after gains_after ) ”
  &&  “ (HeapParentsFrom requirements_after root hi ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_after)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_after)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
) \/
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) >= (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  TT && emp 
|--
  “ (HeapParentsFrom requirements_now root hi ) ”
  &&  emp
).

Definition sift_caves_return_wit_2_split_goal_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) >= (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (HeapParentsFrom requirements_now root hi )
.

Definition sift_caves_return_wit_3 :=
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : (((2 * root ) + 1 ) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root ) + 1 ))) (PreH11 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  EX (requirements_after: (@list Z))  (gains_after: (@list Z)) ,
  “ (((@Zlength Z) (requirements_after)) = n) ”
  &&  “ (((@Zlength Z) (gains_after)) = n) ”
  &&  “ (ParallelPermutation requirements gains requirements_after gains_after ) ”
  &&  “ (HeapParentsFrom requirements_after root hi ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_after)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_after)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
) \/
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : (((2 * root ) + 1 ) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root ) + 1 ))) (PreH11 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  TT && emp 
|--
  “ (HeapParentsFrom requirements_now root hi ) ”
  &&  emp
).

Definition sift_caves_return_wit_3_split_goal_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : (((2 * root ) + 1 ) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root ) + 1 ))) (PreH11 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (HeapParentsFrom requirements_now root hi )
.

Definition sift_caves_return_wit_4 :=
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root_2 ) + 1 ))) (PreH11 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH14 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH15 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  EX (requirements_after: (@list Z))  (gains_after: (@list Z)) ,
  “ (((@Zlength Z) (requirements_after)) = n) ”
  &&  “ (((@Zlength Z) (gains_after)) = n) ”
  &&  “ (ParallelPermutation requirements gains requirements_after gains_after ) ”
  &&  “ (HeapParentsFrom requirements_after root hi ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_after)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_after)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
) \/
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root_2 ) + 1 ))) (PreH11 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH14 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH15 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  TT && emp 
|--
  “ (HeapParentsFrom requirements_now root hi ) ”
  &&  emp
).

Definition sift_caves_return_wit_4_split_goal_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= ((2 * root_2 ) + 1 ))) (PreH11 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH14 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH15 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (HeapParentsFrom requirements_now root hi )
.

Definition sift_caves_partial_solve_wit_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) <= hi)) (PreH2 : (((2 * root_2 ) + 1 ) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= hi)) (PreH10 : (hi < n)) (PreH11 : (0 <= ((2 * root_2 ) + 1 ))) (PreH12 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH15 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH16 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH18 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= hi) ”
  &&  “ (((2 * root_2 ) + 1 ) <= hi) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2 ) ”
  &&  “ ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) ”
  &&  “ ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + (((2 * root_2 ) + 1 ) * sizeof(INT64)))) # Int64  |-> (Znth ((2 * root_2 ) + 1 ) requirements_now 0))
  **  (Int64Array.missing_i req ((2 * root_2 ) + 1 ) 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_2 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : ((((2 * root ) + 1 ) + 1 ) <= hi)) (PreH2 : (((2 * root ) + 1 ) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root)) (PreH9 : (root <= hi)) (PreH10 : (hi < n)) (PreH11 : (0 <= ((2 * root ) + 1 ))) (PreH12 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((((2 * root ) + 1 ) + 1 ) <= hi) ”
  &&  “ (((2 * root ) + 1 ) <= hi) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root ) + 1 )) ”
  &&  “ (((2 * root ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + (((2 * root ) + 1 ) * sizeof(INT64)))) # Int64  |-> (Znth ((2 * root ) + 1 ) requirements_now 0))
  **  (Int64Array.missing_i req ((2 * root ) + 1 ) 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_3 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) <= hi)) (PreH2 : (((2 * root_2 ) + 1 ) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= hi)) (PreH10 : (hi < n)) (PreH11 : (0 <= ((2 * root_2 ) + 1 ))) (PreH12 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH15 : ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH16 : ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH18 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= hi) ”
  &&  “ (((2 * root_2 ) + 1 ) <= hi) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2 ) ”
  &&  “ ((((2 * root_2 ) + 1 ) <= hi) -> ((Znth ((2 * root_2 ) + 1 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) ”
  &&  “ ((((2 * root_2 ) + 2 ) <= hi) -> ((Znth ((2 * root_2 ) + 2 ) requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + ((((2 * root_2 ) + 1 ) + 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (((2 * root_2 ) + 1 ) + 1 ) requirements_now 0))
  **  (Int64Array.missing_i req (((2 * root_2 ) + 1 ) + 1 ) 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_4 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z))  (PreH1 : ((((2 * root ) + 1 ) + 1 ) <= hi)) (PreH2 : (((2 * root ) + 1 ) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root)) (PreH9 : (root <= hi)) (PreH10 : (hi < n)) (PreH11 : (0 <= ((2 * root ) + 1 ))) (PreH12 : (((2 * root ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((((2 * root ) + 1 ) + 1 ) <= hi) ”
  &&  “ (((2 * root ) + 1 ) <= hi) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= ((2 * root ) + 1 )) ”
  &&  “ (((2 * root ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + ((((2 * root ) + 1 ) + 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (((2 * root ) + 1 ) + 1 ) requirements_now 0))
  **  (Int64Array.missing_i req (((2 * root ) + 1 ) + 1 ) 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_5 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements_now)) = n)) (PreH4 : (((@Zlength Z) (gains_now)) = n)) (PreH5 : (0 <= root)) (PreH6 : (root <= root)) (PreH7 : (root <= hi)) (PreH8 : (hi < n)) (PreH9 : (0 <= child)) (PreH10 : (child <= hi)) (PreH11 : (SelectedLargerChild requirements_now root hi child )) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root hi child ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + (root * sizeof(INT64)))) # Int64  |-> (Znth root requirements_now 0))
  **  (Int64Array.missing_i req root 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_6 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements_now)) = n)) (PreH4 : (((@Zlength Z) (gains_now)) = n)) (PreH5 : (0 <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 <= hi)) (PreH8 : (hi < n)) (PreH9 : (0 <= child)) (PreH10 : (child <= hi)) (PreH11 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH12 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root_2 hi child ) ”
  &&  “ ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2 ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + (root_2 * sizeof(INT64)))) # Int64  |-> (Znth root_2 requirements_now 0))
  **  (Int64Array.missing_i req root_2 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_7 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements_now)) = n)) (PreH4 : (((@Zlength Z) (gains_now)) = n)) (PreH5 : (0 <= root)) (PreH6 : (root <= root)) (PreH7 : (root <= hi)) (PreH8 : (hi < n)) (PreH9 : (0 <= child)) (PreH10 : (child <= hi)) (PreH11 : (SelectedLargerChild requirements_now root hi child )) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH14 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root hi child ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + (child * sizeof(INT64)))) # Int64  |-> (Znth child requirements_now 0))
  **  (Int64Array.missing_i req child 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_8 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements_now)) = n)) (PreH4 : (((@Zlength Z) (gains_now)) = n)) (PreH5 : (0 <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 <= hi)) (PreH8 : (hi < n)) (PreH9 : (0 <= child)) (PreH10 : (child <= hi)) (PreH11 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH12 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root_2 hi child ) ”
  &&  “ ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2 ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + (child * sizeof(INT64)))) # Int64  |-> (Znth child requirements_now 0))
  **  (Int64Array.missing_i req child 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_9 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((Znth root requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root hi child ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + (root * sizeof(INT64)))) # Int64  |-> (Znth root requirements_now 0))
  **  (Int64Array.missing_i req root 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_10 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root_2 hi child ) ”
  &&  “ ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2 ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + (root_2 * sizeof(INT64)))) # Int64  |-> (Znth root_2 requirements_now 0))
  **  (Int64Array.missing_i req root_2 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_11 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((Znth root requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root hi child ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + (child * sizeof(INT64)))) # Int64  |-> (Znth child requirements_now 0))
  **  (Int64Array.missing_i req child 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_12 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((Znth root requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root hi child ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + (root * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i req root 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_13 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root_2 hi child ) ”
  &&  “ ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2 ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + (child * sizeof(INT64)))) # Int64  |-> (Znth child requirements_now 0))
  **  (Int64Array.missing_i req child 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_14 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root_2 hi child ) ”
  &&  “ ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2 ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + (root_2 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i req root_2 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_15 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n ((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)) )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((Znth root requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root hi child ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + (child * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i req child 0 n ((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)) )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_16 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n ((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)) )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root_2 hi child ) ”
  &&  “ ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2 ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((req + (child * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i req child 0 n ((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)) )
  **  (Int64Array.full gain n gains_now )
.

Definition sift_caves_partial_solve_wit_17 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((Znth root requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root hi child ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((gain + (root * sizeof(INT64)))) # Int64  |-> (Znth root gains_now 0))
  **  (Int64Array.missing_i gain root 0 n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) )
.

Definition sift_caves_partial_solve_wit_18 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root_2 hi child ) ”
  &&  “ ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2 ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((gain + (root_2 * sizeof(INT64)))) # Int64  |-> (Znth root_2 gains_now 0))
  **  (Int64Array.missing_i gain root_2 0 n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) )
.

Definition sift_caves_partial_solve_wit_19 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full gain n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) )
|--
  “ ((Znth root requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root hi child ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((gain + (child * sizeof(INT64)))) # Int64  |-> (Znth child gains_now 0))
  **  (Int64Array.missing_i gain child 0 n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) )
.

Definition sift_caves_partial_solve_wit_20 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full gain n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) )
|--
  “ ((Znth root requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root hi child ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((gain + (root * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i gain root 0 n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) )
.

Definition sift_caves_partial_solve_wit_21 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full gain n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) )
|--
  “ ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root_2 hi child ) ”
  &&  “ ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2 ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((gain + (child * sizeof(INT64)))) # Int64  |-> (Znth child gains_now 0))
  **  (Int64Array.missing_i gain child 0 n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) )
.

Definition sift_caves_partial_solve_wit_22 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full gain n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) )
|--
  “ ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root_2 hi child ) ”
  &&  “ ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2 ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((gain + (root_2 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i gain root_2 0 n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) )
.

Definition sift_caves_partial_solve_wit_23 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (child: Z)  (PreH1 : ((Znth root requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child )) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root )) (PreH15 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full gain n ((@replace_Znth Z) (root) ((Znth child gains_now 0)) (gains_now)) )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) )
|--
  “ ((Znth root requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root hi child ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((gain + (child * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i gain child 0 n ((@replace_Znth Z) (root) ((Znth child gains_now 0)) (gains_now)) )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root requirements_now 0)) (((@replace_Znth Z) (root) ((Znth child requirements_now 0)) (requirements_now)))) )
.

Definition sift_caves_partial_solve_wit_24 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (req: Z) (gain: Z) (root: Z) (hi: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements_now)) = n)) (PreH5 : (((@Zlength Z) (gains_now)) = n)) (PreH6 : (0 <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : (0 <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child )) (PreH13 : ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2 )) (PreH16 : (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements)))) (PreH17 : (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains)))),
  (Int64Array.full gain n ((@replace_Znth Z) (root_2) ((Znth child gains_now 0)) (gains_now)) )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) )
|--
  “ ((Znth root_2 requirements_now 0) < (Znth child requirements_now 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= hi) ”
  &&  “ (SelectedLargerChild requirements_now root_2 hi child ) ”
  &&  “ ((Znth child requirements_now 0) <= (Znth ((root_2 - 1 ) ÷ 2 ) requirements_now 0)) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2 ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_now)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_now)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (((gain + (child * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i gain child 0 n ((@replace_Znth Z) (root_2) ((Znth child gains_now 0)) (gains_now)) )
  **  (Int64Array.full req n ((@replace_Znth Z) (child) ((Znth root_2 requirements_now 0)) (((@replace_Znth Z) (root_2) ((Znth child requirements_now 0)) (requirements_now)))) )
.

(*----- Function sort_caves -----*)

Definition sort_caves_safety_wit_1 :=
(
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )
|--
  “ (((n ÷ 2 ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n ÷ 2 ) - 1 )) ”
) \/
(
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )
|--
  “ (((n ÷ 2 ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n ÷ 2 ) - 1 )) ”
).

Definition sort_caves_safety_wit_1_split_goal_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )
|--
  “ (((n ÷ 2 ) - 1 ) <= INT_MAX) ”
.

Definition sort_caves_safety_wit_1_split_goal_2 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )
|--
  “ ((INT_MIN) <= ((n ÷ 2 ) - 1 )) ”
.

Definition sort_caves_safety_wit_2 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )
|--
  “ ((n <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition sort_caves_safety_wit_3 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sort_caves_safety_wit_4 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_caves_safety_wit_5 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : ((-1) <= root)) (PreH8 : (root <= ((n ÷ 2 ) - 1 ))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH10 : (HeapParentsFrom requirements_now (root + 1 ) (n - 1 ) )),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_caves_safety_wit_6 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= ((n ÷ 2 ) - 1 ))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH10 : (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root )),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition sort_caves_safety_wit_7 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= ((n ÷ 2 ) - 1 ))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH10 : (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root )),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_caves_safety_wit_8 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after )) (PreH4 : (HeapParentsFrom requirements_after root (n - 1 ) )) (PreH5 : (((@sublist Z) (((n - 1 ) + 1 )) (n) (requirements_after)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (requirements_now)))) (PreH6 : (((@sublist Z) (((n - 1 ) + 1 )) (n) (gains_after)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Z) (requirements)) = n)) (PreH10 : (((@Zlength Z) (gains)) = n)) (PreH11 : (((@Zlength Z) (requirements_now)) = n)) (PreH12 : (((@Zlength Z) (gains_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= ((n ÷ 2 ) - 1 ))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH16 : (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root )),
  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
|--
  “ ((root - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (root - 1 )) ”
.

Definition sort_caves_safety_wit_9 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after )) (PreH4 : (HeapParentsFrom requirements_after root (n - 1 ) )) (PreH5 : (((@sublist Z) (((n - 1 ) + 1 )) (n) (requirements_after)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (requirements_now)))) (PreH6 : (((@sublist Z) (((n - 1 ) + 1 )) (n) (gains_after)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Z) (requirements)) = n)) (PreH10 : (((@Zlength Z) (gains)) = n)) (PreH11 : (((@Zlength Z) (requirements_now)) = n)) (PreH12 : (((@Zlength Z) (gains_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= ((n ÷ 2 ) - 1 ))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH16 : (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root )),
  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_caves_safety_wit_10 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z)  (PreH1 : (root < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((n ÷ 2 ) - 1 ))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH11 : (HeapParentsFrom requirements_now (root + 1 ) (n - 1 ) )),
  ((( &( "hi" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition sort_caves_safety_wit_11 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z)  (PreH1 : (root < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((n ÷ 2 ) - 1 ))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH11 : (HeapParentsFrom requirements_now (root + 1 ) (n - 1 ) )),
  ((( &( "hi" ) )) # Int  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_caves_safety_wit_12 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (0 <= hi)) (PreH8 : (hi <= (n - 1 ))) (PreH9 : (HeapSortState requirements gains requirements_now gains_now hi )),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_caves_safety_wit_13 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  ((( &( "t" ) )) # Int64  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_caves_safety_wit_14 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (Int64Array.full req n requirements_now )
  **  ((( &( "t" ) )) # Int64  |-> (Znth 0 requirements_now 0))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (Int64Array.full gain n gains_now )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_caves_safety_wit_15 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (Int64Array.full req n ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) )
  **  ((( &( "t" ) )) # Int64  |-> (Znth 0 requirements_now 0))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (Int64Array.full gain n gains_now )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_caves_safety_wit_16 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (Int64Array.full gain n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) )
  **  ((( &( "t" ) )) # Int64  |-> (Znth 0 gains_now 0))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_caves_safety_wit_17 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (1 <= hi)) (PreH8 : (hi <= (n - 1 ))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH10 : (HeapOrderedExceptAtFrom requirements_now 0 (hi - 1 ) 0 )) (PreH11 : (increasing ((@sublist Z) (hi) (n) (requirements_now)) )) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < hi)) /\ (hi <= q)) /\ (q < n)) -> ((Znth p requirements_now 0) <= (Znth q requirements_now 0)))),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
  **  ((( &( "t" ) )) # Int64  |->_)
|--
  “ ((hi - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (hi - 1 )) ”
.

Definition sort_caves_safety_wit_18 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (1 <= hi)) (PreH8 : (hi <= (n - 1 ))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH10 : (HeapOrderedExceptAtFrom requirements_now 0 (hi - 1 ) 0 )) (PreH11 : (increasing ((@sublist Z) (hi) (n) (requirements_now)) )) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < hi)) /\ (hi <= q)) /\ (q < n)) -> ((Znth p requirements_now 0) <= (Znth q requirements_now 0)))),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
  **  ((( &( "t" ) )) # Int64  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_caves_safety_wit_19 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (1 <= hi)) (PreH8 : (hi <= (n - 1 ))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH10 : (HeapOrderedExceptAtFrom requirements_now 0 (hi - 1 ) 0 )) (PreH11 : (increasing ((@sublist Z) (hi) (n) (requirements_now)) )) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < hi)) /\ (hi <= q)) /\ (q < n)) -> ((Znth p requirements_now 0) <= (Znth q requirements_now 0)))),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
  **  ((( &( "t" ) )) # Int64  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_caves_safety_wit_20 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after )) (PreH4 : (HeapParentsFrom requirements_after 0 (hi - 1 ) )) (PreH5 : (((@sublist Z) (((hi - 1 ) + 1 )) (n) (requirements_after)) = ((@sublist Z) (((hi - 1 ) + 1 )) (n) (requirements_now)))) (PreH6 : (((@sublist Z) (((hi - 1 ) + 1 )) (n) (gains_after)) = ((@sublist Z) (((hi - 1 ) + 1 )) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Z) (requirements)) = n)) (PreH10 : (((@Zlength Z) (gains)) = n)) (PreH11 : (((@Zlength Z) (requirements_now)) = n)) (PreH12 : (((@Zlength Z) (gains_now)) = n)) (PreH13 : (1 <= hi)) (PreH14 : (hi <= (n - 1 ))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH16 : (HeapOrderedExceptAtFrom requirements_now 0 (hi - 1 ) 0 )) (PreH17 : (increasing ((@sublist Z) (hi) (n) (requirements_now)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < hi)) /\ (hi <= q)) /\ (q < n)) -> ((Znth p requirements_now 0) <= (Znth q requirements_now 0)))),
  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ ((hi - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (hi - 1 )) ”
.

Definition sort_caves_safety_wit_21 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after )) (PreH4 : (HeapParentsFrom requirements_after 0 (hi - 1 ) )) (PreH5 : (((@sublist Z) (((hi - 1 ) + 1 )) (n) (requirements_after)) = ((@sublist Z) (((hi - 1 ) + 1 )) (n) (requirements_now)))) (PreH6 : (((@sublist Z) (((hi - 1 ) + 1 )) (n) (gains_after)) = ((@sublist Z) (((hi - 1 ) + 1 )) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Z) (requirements)) = n)) (PreH10 : (((@Zlength Z) (gains)) = n)) (PreH11 : (((@Zlength Z) (requirements_now)) = n)) (PreH12 : (((@Zlength Z) (gains_now)) = n)) (PreH13 : (1 <= hi)) (PreH14 : (hi <= (n - 1 ))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH16 : (HeapOrderedExceptAtFrom requirements_now 0 (hi - 1 ) 0 )) (PreH17 : (increasing ((@sublist Z) (hi) (n) (requirements_now)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < hi)) /\ (hi <= q)) /\ (q < n)) -> ((Znth p requirements_now 0) <= (Znth q requirements_now 0)))),
  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_caves_entail_wit_1 :=
(
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)),
  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )
|--
  EX (requirements_now: (@list Z))  (gains_now: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ ((-1) <= ((n ÷ 2 ) - 1 )) ”
  &&  “ (((n ÷ 2 ) - 1 ) <= ((n ÷ 2 ) - 1 )) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapParentsFrom requirements_now (((n ÷ 2 ) - 1 ) + 1 ) (n - 1 ) ) ”
  &&  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
) \/
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)),
  TT && emp 
|--
  “ (HeapParentsFrom requirements (((n ÷ 2 ) - 1 ) + 1 ) (n - 1 ) ) ”
  &&  “ (ParallelPermutation requirements gains requirements gains ) ”
  &&  “ ((-1) <= ((n ÷ 2 ) - 1 )) ”
  &&  emp
).

Definition sort_caves_entail_wit_1_split_goal_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)),
  (HeapParentsFrom requirements (((n ÷ 2 ) - 1 ) + 1 ) (n - 1 ) )
.

Definition sort_caves_entail_wit_1_split_goal_2 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)),
  (ParallelPermutation requirements gains requirements gains )
.

Definition sort_caves_entail_wit_1_split_goal_3 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)),
  ((-1) <= ((n ÷ 2 ) - 1 ))
.

Definition sort_caves_entail_wit_2 :=
(
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z)  (PreH1 : (root >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((n ÷ 2 ) - 1 ))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH11 : (HeapParentsFrom requirements_now (root + 1 ) (n - 1 ) )),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= ((n ÷ 2 ) - 1 )) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 root (n - 1 ) root ) ”
  &&  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 )
) \/
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z)  (PreH1 : (root >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((n ÷ 2 ) - 1 ))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH11 : (HeapParentsFrom requirements_now (root + 1 ) (n - 1 ) )),
  TT && emp 
|--
  “ (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root ) ”
  &&  emp
).

Definition sort_caves_entail_wit_2_split_goal_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z)  (PreH1 : (root >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((n ÷ 2 ) - 1 ))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH11 : (HeapParentsFrom requirements_now (root + 1 ) (n - 1 ) )),
  (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root )
.

Definition sort_caves_entail_wit_3 :=
(
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after )) (PreH4 : (HeapParentsFrom requirements_after root (n - 1 ) )) (PreH5 : (((@sublist Z) (((n - 1 ) + 1 )) (n) (requirements_after)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (requirements_now)))) (PreH6 : (((@sublist Z) (((n - 1 ) + 1 )) (n) (gains_after)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Z) (requirements)) = n)) (PreH10 : (((@Zlength Z) (gains)) = n)) (PreH11 : (((@Zlength Z) (requirements_now)) = n)) (PreH12 : (((@Zlength Z) (gains_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= ((n ÷ 2 ) - 1 ))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH16 : (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root )),
  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
|--
  EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ ((-1) <= (root - 1 )) ”
  &&  “ ((root - 1 ) <= ((n ÷ 2 ) - 1 )) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapParentsFrom requirements_now_2 ((root - 1 ) + 1 ) (n - 1 ) ) ”
  &&  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 )
) \/
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after )) (PreH4 : (HeapParentsFrom requirements_after root (n - 1 ) )) (PreH5 : (((@sublist Z) (((n - 1 ) + 1 )) (n) (requirements_after)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (requirements_now)))) (PreH6 : (((@sublist Z) (((n - 1 ) + 1 )) (n) (gains_after)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Z) (requirements)) = n)) (PreH10 : (((@Zlength Z) (gains)) = n)) (PreH11 : (((@Zlength Z) (requirements_now)) = n)) (PreH12 : (((@Zlength Z) (gains_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= ((n ÷ 2 ) - 1 ))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH16 : (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root )),
  TT && emp 
|--
  “ (HeapParentsFrom requirements_after ((root - 1 ) + 1 ) (n - 1 ) ) ”
  &&  “ (ParallelPermutation requirements gains requirements_after gains_after ) ”
  &&  emp
).

Definition sort_caves_entail_wit_3_split_goal_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after )) (PreH4 : (HeapParentsFrom requirements_after root (n - 1 ) )) (PreH5 : (((@sublist Z) (((n - 1 ) + 1 )) (n) (requirements_after)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (requirements_now)))) (PreH6 : (((@sublist Z) (((n - 1 ) + 1 )) (n) (gains_after)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Z) (requirements)) = n)) (PreH10 : (((@Zlength Z) (gains)) = n)) (PreH11 : (((@Zlength Z) (requirements_now)) = n)) (PreH12 : (((@Zlength Z) (gains_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= ((n ÷ 2 ) - 1 ))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH16 : (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root )),
  (HeapParentsFrom requirements_after ((root - 1 ) + 1 ) (n - 1 ) )
.

Definition sort_caves_entail_wit_3_split_goal_2 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after )) (PreH4 : (HeapParentsFrom requirements_after root (n - 1 ) )) (PreH5 : (((@sublist Z) (((n - 1 ) + 1 )) (n) (requirements_after)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (requirements_now)))) (PreH6 : (((@sublist Z) (((n - 1 ) + 1 )) (n) (gains_after)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Z) (requirements)) = n)) (PreH10 : (((@Zlength Z) (gains)) = n)) (PreH11 : (((@Zlength Z) (requirements_now)) = n)) (PreH12 : (((@Zlength Z) (gains_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= ((n ÷ 2 ) - 1 ))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH16 : (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root )),
  (ParallelPermutation requirements gains requirements_after gains_after )
.

Definition sort_caves_entail_wit_4 :=
(
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z)  (PreH1 : (root < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((n ÷ 2 ) - 1 ))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH11 : (HeapParentsFrom requirements_now (root + 1 ) (n - 1 ) )),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) <= (n - 1 )) ”
  &&  “ (HeapSortState requirements gains requirements_now_2 gains_now_2 (n - 1 ) ) ”
  &&  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 )
) \/
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z)  (PreH1 : (root < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((n ÷ 2 ) - 1 ))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH11 : (HeapParentsFrom requirements_now (root + 1 ) (n - 1 ) )),
  TT && emp 
|--
  “ (HeapSortState requirements gains requirements_now gains_now (n - 1 ) ) ”
  &&  emp
).

Definition sort_caves_entail_wit_4_split_goal_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z)  (PreH1 : (root < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((n ÷ 2 ) - 1 ))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH11 : (HeapParentsFrom requirements_now (root + 1 ) (n - 1 ) )),
  (HeapSortState requirements gains requirements_now gains_now (n - 1 ) )
.

Definition sort_caves_entail_wit_5 :=
(
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (Int64Array.full gain n ((@replace_Znth Z) (hi) ((Znth 0 gains_now 0)) (((@replace_Znth Z) (0) ((Znth hi gains_now 0)) (gains_now)))) )
  **  (Int64Array.full req n ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) )
  **  ((( &( "t" ) )) # Int64  |-> (Znth 0 gains_now 0))
|--
  EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (1 <= hi) ”
  &&  “ (hi <= (n - 1 )) ”
  &&  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now_2 0 (hi - 1 ) 0 ) ”
  &&  “ (increasing ((@sublist Z) (hi) (n) (requirements_now_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < hi)) /\ (hi <= q)) /\ (q < n)) -> ((Znth p requirements_now_2 0) <= (Znth q requirements_now_2 0))) ”
  &&  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 )
  **  ((( &( "t" ) )) # Int64  |->_)
) \/
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  TT && emp 
|--
  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < hi)) /\ (hi <= q)) /\ (q < n)) -> ((Znth p ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) 0) <= (Znth q ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) 0))) ”
  &&  “ (increasing ((@sublist Z) (hi) (n) (((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))))) ) ”
  &&  “ (HeapOrderedExceptAtFrom ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) 0 (hi - 1 ) 0 ) ”
  &&  “ (ParallelPermutation requirements gains ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) ((@replace_Znth Z) (hi) ((Znth 0 gains_now 0)) (((@replace_Znth Z) (0) ((Znth hi gains_now 0)) (gains_now)))) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (hi) ((Znth 0 gains_now 0)) (((@replace_Znth Z) (0) ((Znth hi gains_now 0)) (gains_now)))))) = n) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))))) = n) ”
  &&  emp
).

Definition sort_caves_entail_wit_5_split_goal_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < hi)) /\ (hi <= q)) /\ (q < n)) -> ((Znth p ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) 0) <= (Znth q ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) 0)))
.

Definition sort_caves_entail_wit_5_split_goal_2 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (increasing ((@sublist Z) (hi) (n) (((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))))) )
.

Definition sort_caves_entail_wit_5_split_goal_3 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (HeapOrderedExceptAtFrom ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) 0 (hi - 1 ) 0 )
.

Definition sort_caves_entail_wit_5_split_goal_4 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (ParallelPermutation requirements gains ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) ((@replace_Znth Z) (hi) ((Znth 0 gains_now 0)) (((@replace_Znth Z) (0) ((Znth hi gains_now 0)) (gains_now)))) )
.

Definition sort_caves_entail_wit_5_split_goal_5 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (((@Zlength Z) (((@replace_Znth Z) (hi) ((Znth 0 gains_now 0)) (((@replace_Znth Z) (0) ((Znth hi gains_now 0)) (gains_now)))))) = n)
.

Definition sort_caves_entail_wit_5_split_goal_6 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (((@Zlength Z) (((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))))) = n)
.

Definition sort_caves_entail_wit_6 :=
(
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after )) (PreH4 : (HeapParentsFrom requirements_after 0 (hi - 1 ) )) (PreH5 : (((@sublist Z) (((hi - 1 ) + 1 )) (n) (requirements_after)) = ((@sublist Z) (((hi - 1 ) + 1 )) (n) (requirements_now)))) (PreH6 : (((@sublist Z) (((hi - 1 ) + 1 )) (n) (gains_after)) = ((@sublist Z) (((hi - 1 ) + 1 )) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Z) (requirements)) = n)) (PreH10 : (((@Zlength Z) (gains)) = n)) (PreH11 : (((@Zlength Z) (requirements_now)) = n)) (PreH12 : (((@Zlength Z) (gains_now)) = n)) (PreH13 : (1 <= hi)) (PreH14 : (hi <= (n - 1 ))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH16 : (HeapOrderedExceptAtFrom requirements_now 0 (hi - 1 ) 0 )) (PreH17 : (increasing ((@sublist Z) (hi) (n) (requirements_now)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < hi)) /\ (hi <= q)) /\ (q < n)) -> ((Znth p requirements_now 0) <= (Znth q requirements_now 0)))),
  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
|--
  EX (requirements_now_2: (@list Z))  (gains_now_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_now_2)) = n) ”
  &&  “ (0 <= (hi - 1 )) ”
  &&  “ ((hi - 1 ) <= (n - 1 )) ”
  &&  “ (HeapSortState requirements gains requirements_now_2 gains_now_2 (hi - 1 ) ) ”
  &&  (Int64Array.full req n requirements_now_2 )
  **  (Int64Array.full gain n gains_now_2 )
) \/
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after )) (PreH4 : (HeapParentsFrom requirements_after 0 (hi - 1 ) )) (PreH5 : (((@sublist Z) (((hi - 1 ) + 1 )) (n) (requirements_after)) = ((@sublist Z) (((hi - 1 ) + 1 )) (n) (requirements_now)))) (PreH6 : (((@sublist Z) (((hi - 1 ) + 1 )) (n) (gains_after)) = ((@sublist Z) (((hi - 1 ) + 1 )) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Z) (requirements)) = n)) (PreH10 : (((@Zlength Z) (gains)) = n)) (PreH11 : (((@Zlength Z) (requirements_now)) = n)) (PreH12 : (((@Zlength Z) (gains_now)) = n)) (PreH13 : (1 <= hi)) (PreH14 : (hi <= (n - 1 ))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH16 : (HeapOrderedExceptAtFrom requirements_now 0 (hi - 1 ) 0 )) (PreH17 : (increasing ((@sublist Z) (hi) (n) (requirements_now)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < hi)) /\ (hi <= q)) /\ (q < n)) -> ((Znth p requirements_now 0) <= (Znth q requirements_now 0)))),
  TT && emp 
|--
  “ (HeapSortState requirements gains requirements_after gains_after (hi - 1 ) ) ”
  &&  emp
).

Definition sort_caves_entail_wit_6_split_goal_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after )) (PreH4 : (HeapParentsFrom requirements_after 0 (hi - 1 ) )) (PreH5 : (((@sublist Z) (((hi - 1 ) + 1 )) (n) (requirements_after)) = ((@sublist Z) (((hi - 1 ) + 1 )) (n) (requirements_now)))) (PreH6 : (((@sublist Z) (((hi - 1 ) + 1 )) (n) (gains_after)) = ((@sublist Z) (((hi - 1 ) + 1 )) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Z) (requirements)) = n)) (PreH10 : (((@Zlength Z) (gains)) = n)) (PreH11 : (((@Zlength Z) (requirements_now)) = n)) (PreH12 : (((@Zlength Z) (gains_now)) = n)) (PreH13 : (1 <= hi)) (PreH14 : (hi <= (n - 1 ))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH16 : (HeapOrderedExceptAtFrom requirements_now 0 (hi - 1 ) 0 )) (PreH17 : (increasing ((@sublist Z) (hi) (n) (requirements_now)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < hi)) /\ (hi <= q)) /\ (q < n)) -> ((Znth p requirements_now 0) <= (Znth q requirements_now 0)))),
  (HeapSortState requirements gains requirements_after gains_after (hi - 1 ) )
.

Definition sort_caves_return_wit_1 :=
(
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  EX (requirements_after: (@list Z))  (gains_after: (@list Z)) ,
  “ (((@Zlength Z) (requirements_after)) = n) ”
  &&  “ (((@Zlength Z) (gains_after)) = n) ”
  &&  “ (ParallelPermutation requirements gains requirements_after gains_after ) ”
  &&  “ (increasing requirements_after ) ”
  &&  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
) \/
(
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  TT && emp 
|--
  “ (increasing requirements_now ) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  emp
).

Definition sort_caves_return_wit_1_split_goal_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (increasing requirements_now )
.

Definition sort_caves_return_wit_1_split_goal_2 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (ParallelPermutation requirements gains requirements_now gains_now )
.

Definition sort_caves_partial_solve_wit_1_pure :=
(
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= ((n ÷ 2 ) - 1 ))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH10 : (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root )),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (root <= (n - 1 )) ”
) \/
(
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z)  (PreH1 : (root <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (requirements)) = n)) (PreH8 : (((@Zlength Z) (gains)) = n)) (PreH9 : (((@Zlength Z) (requirements_now)) = n)) (PreH10 : (((@Zlength Z) (gains_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= ((n ÷ 2 ) - 1 ))) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root )),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (root <= (n - 1 )) ”
).

Definition sort_caves_partial_solve_wit_1_pure_split_goal_1 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z)  (PreH1 : (root <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (requirements)) = n)) (PreH8 : (((@Zlength Z) (gains)) = n)) (PreH9 : (((@Zlength Z) (requirements_now)) = n)) (PreH10 : (((@Zlength Z) (gains_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= ((n ÷ 2 ) - 1 ))) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root )),
  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (root <= (n - 1 )) ”
.

Definition sort_caves_partial_solve_wit_1_aux :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (root: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= ((n ÷ 2 ) - 1 ))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH10 : (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root )),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= ((n ÷ 2 ) - 1 )) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now root (n - 1 ) root ) ”
  &&  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sort_caves_partial_solve_wit_1 := sort_caves_partial_solve_wit_1_pure -> sort_caves_partial_solve_wit_1_aux.

Definition sort_caves_partial_solve_wit_2 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (hi > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= hi) ”
  &&  “ (hi <= (n - 1 )) ”
  &&  “ (HeapSortState requirements gains requirements_now gains_now hi ) ”
  &&  (((req + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 requirements_now 0))
  **  (Int64Array.missing_i req 0 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sort_caves_partial_solve_wit_3 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (hi > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= hi) ”
  &&  “ (hi <= (n - 1 )) ”
  &&  “ (HeapSortState requirements gains requirements_now gains_now hi ) ”
  &&  (((req + (hi * sizeof(INT64)))) # Int64  |-> (Znth hi requirements_now 0))
  **  (Int64Array.missing_i req hi 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sort_caves_partial_solve_wit_4 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (hi > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= hi) ”
  &&  “ (hi <= (n - 1 )) ”
  &&  “ (HeapSortState requirements gains requirements_now gains_now hi ) ”
  &&  (((req + (0 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i req 0 0 n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

Definition sort_caves_partial_solve_wit_5 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (Int64Array.full req n ((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)) )
  **  (Int64Array.full gain n gains_now )
|--
  “ (hi > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= hi) ”
  &&  “ (hi <= (n - 1 )) ”
  &&  “ (HeapSortState requirements gains requirements_now gains_now hi ) ”
  &&  (((req + (hi * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i req hi 0 n ((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)) )
  **  (Int64Array.full gain n gains_now )
.

Definition sort_caves_partial_solve_wit_6 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (Int64Array.full req n ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) )
  **  (Int64Array.full gain n gains_now )
|--
  “ (hi > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= hi) ”
  &&  “ (hi <= (n - 1 )) ”
  &&  “ (HeapSortState requirements gains requirements_now gains_now hi ) ”
  &&  (((gain + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 gains_now 0))
  **  (Int64Array.missing_i gain 0 0 n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) )
.

Definition sort_caves_partial_solve_wit_7 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (Int64Array.full gain n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) )
|--
  “ (hi > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= hi) ”
  &&  “ (hi <= (n - 1 )) ”
  &&  “ (HeapSortState requirements gains requirements_now gains_now hi ) ”
  &&  (((gain + (hi * sizeof(INT64)))) # Int64  |-> (Znth hi gains_now 0))
  **  (Int64Array.missing_i gain hi 0 n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) )
.

Definition sort_caves_partial_solve_wit_8 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (Int64Array.full gain n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) )
|--
  “ (hi > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= hi) ”
  &&  “ (hi <= (n - 1 )) ”
  &&  “ (HeapSortState requirements gains requirements_now gains_now hi ) ”
  &&  (((gain + (0 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i gain 0 0 n gains_now )
  **  (Int64Array.full req n ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) )
.

Definition sort_caves_partial_solve_wit_9 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (hi > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (requirements)) = n)) (PreH5 : (((@Zlength Z) (gains)) = n)) (PreH6 : (((@Zlength Z) (requirements_now)) = n)) (PreH7 : (((@Zlength Z) (gains_now)) = n)) (PreH8 : (0 <= hi)) (PreH9 : (hi <= (n - 1 ))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi )),
  (Int64Array.full gain n ((@replace_Znth Z) (0) ((Znth hi gains_now 0)) (gains_now)) )
  **  (Int64Array.full req n ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) )
|--
  “ (hi > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= hi) ”
  &&  “ (hi <= (n - 1 )) ”
  &&  “ (HeapSortState requirements gains requirements_now gains_now hi ) ”
  &&  (((gain + (hi * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i gain hi 0 n ((@replace_Znth Z) (0) ((Znth hi gains_now 0)) (gains_now)) )
  **  (Int64Array.full req n ((@replace_Znth Z) (hi) ((Znth 0 requirements_now 0)) (((@replace_Znth Z) (0) ((Znth hi requirements_now 0)) (requirements_now)))) )
.

Definition sort_caves_partial_solve_wit_10 :=
forall (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_now: (@list Z)) (gains_now: (@list Z)) (hi: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (requirements)) = n)) (PreH4 : (((@Zlength Z) (gains)) = n)) (PreH5 : (((@Zlength Z) (requirements_now)) = n)) (PreH6 : (((@Zlength Z) (gains_now)) = n)) (PreH7 : (1 <= hi)) (PreH8 : (hi <= (n - 1 ))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now )) (PreH10 : (HeapOrderedExceptAtFrom requirements_now 0 (hi - 1 ) 0 )) (PreH11 : (increasing ((@sublist Z) (hi) (n) (requirements_now)) )) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < hi)) /\ (hi <= q)) /\ (q < n)) -> ((Znth p requirements_now 0) <= (Znth q requirements_now 0)))),
  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (hi - 1 )) ”
  &&  “ ((hi - 1 ) < n) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now 0 (hi - 1 ) 0 ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (((@Zlength Z) (requirements_now)) = n) ”
  &&  “ (((@Zlength Z) (gains_now)) = n) ”
  &&  “ (1 <= hi) ”
  &&  “ (hi <= (n - 1 )) ”
  &&  “ (ParallelPermutation requirements gains requirements_now gains_now ) ”
  &&  “ (HeapOrderedExceptAtFrom requirements_now 0 (hi - 1 ) 0 ) ”
  &&  “ (increasing ((@sublist Z) (hi) (n) (requirements_now)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < hi)) /\ (hi <= q)) /\ (q < n)) -> ((Znth p requirements_now 0) <= (Znth q requirements_now 0))) ”
  &&  (Int64Array.full req n requirements_now )
  **  (Int64Array.full gain n gains_now )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after )) (PreH4 : (increasing requirements_after )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 < ((@Zlength Z) ((Znth i caves inhabitant)))) /\ (((@Zlength Z) ((Znth i caves inhabitant))) <= 100000)))) (PreH8 : (((@Zlength Z) ((concat (caves)))) <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) ((concat (caves)))))) -> ((1 <= (Znth k (concat (caves)) 0)) /\ ((Znth k (concat (caves)) 0) <= 1000000000)))) (PreH10 : (n = ((@Zlength (@list Z)) (caves)))) (PreH11 : (((@Zlength Z) (requirements)) = n)) (PreH12 : (((@Zlength Z) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains )),
  ((( &( "gained" ) )) # Int64  |->_)
  **  ((( &( "need" ) )) # Int64  |-> 0)
  **  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after )) (PreH4 : (increasing requirements_after )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 < ((@Zlength Z) ((Znth i caves inhabitant)))) /\ (((@Zlength Z) ((Znth i caves inhabitant))) <= 100000)))) (PreH8 : (((@Zlength Z) ((concat (caves)))) <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) ((concat (caves)))))) -> ((1 <= (Znth k (concat (caves)) 0)) /\ ((Znth k (concat (caves)) 0) <= 1000000000)))) (PreH10 : (n = ((@Zlength (@list Z)) (caves)))) (PreH11 : (((@Zlength Z) (requirements)) = n)) (PreH12 : (((@Zlength Z) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains )),
  ((( &( "need" ) )) # Int64  |->_)
  **  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after )) (PreH4 : (increasing requirements_after )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 < ((@Zlength Z) ((Znth i caves inhabitant)))) /\ (((@Zlength Z) ((Znth i caves inhabitant))) <= 100000)))) (PreH8 : (((@Zlength Z) ((concat (caves)))) <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) ((concat (caves)))))) -> ((1 <= (Znth k (concat (caves)) 0)) /\ ((Znth k (concat (caves)) 0) <= 1000000000)))) (PreH10 : (n = ((@Zlength (@list Z)) (caves)))) (PreH11 : (((@Zlength Z) (requirements)) = n)) (PreH12 : (((@Zlength Z) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "gained" ) )) # Int64  |-> 0)
  **  ((( &( "need" ) )) # Int64  |-> 0)
  **  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
(
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (@list Z)) (caves)))) (PreH5 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Z) (gains_sorted)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : (0 <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves )) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full req n requirements_sorted )
  **  ((( &( "start" ) )) # Int64  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> gained)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  (Int64Array.full gain n gains_sorted )
|--
  “ (((Znth i requirements_sorted 0) - gained ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i requirements_sorted 0) - gained )) ”
) \/
(
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (@list Z)) (caves)))) (PreH5 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Z) (gains_sorted)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : (0 <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves )) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full req n requirements_sorted )
  **  ((( &( "start" ) )) # Int64  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> gained)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  (Int64Array.full gain n gains_sorted )
|--
  “ (((Znth i requirements_sorted 0) - gained ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i requirements_sorted 0) - gained )) ”
).

Definition solver_safety_wit_4_split_goal_1 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (@list Z)) (caves)))) (PreH5 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Z) (gains_sorted)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : (0 <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves )) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full req n requirements_sorted )
  **  ((( &( "start" ) )) # Int64  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> gained)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  (Int64Array.full gain n gains_sorted )
|--
  “ (((Znth i requirements_sorted 0) - gained ) <= INT64_MAX) ”
.

Definition solver_safety_wit_4_split_goal_2 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (@list Z)) (caves)))) (PreH5 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Z) (gains_sorted)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : (0 <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves )) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full req n requirements_sorted )
  **  ((( &( "start" ) )) # Int64  |->_)
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> gained)
  **  ((( &( "need" ) )) # Int64  |-> need)
  **  (Int64Array.full gain n gains_sorted )
|--
  “ ((INT64_MIN) <= ((Znth i requirements_sorted 0) - gained )) ”
.

Definition solver_safety_wit_5 :=
(
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full gain n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
  **  ((( &( "start" ) )) # Int64  |-> ((Znth i requirements_sorted 0) - gained ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> gained)
  **  ((( &( "need" ) )) # Int64  |-> ((Znth i requirements_sorted 0) - gained ))
|--
  “ ((gained + (Znth i gains_sorted 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (gained + (Znth i gains_sorted 0) )) ”
) \/
(
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full gain n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
  **  ((( &( "start" ) )) # Int64  |-> ((Znth i requirements_sorted 0) - gained ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> gained)
  **  ((( &( "need" ) )) # Int64  |-> ((Znth i requirements_sorted 0) - gained ))
|--
  “ ((gained + (Znth i gains_sorted 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (gained + (Znth i gains_sorted 0) )) ”
).

Definition solver_safety_wit_5_split_goal_1 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full gain n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
  **  ((( &( "start" ) )) # Int64  |-> ((Znth i requirements_sorted 0) - gained ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> gained)
  **  ((( &( "need" ) )) # Int64  |-> ((Znth i requirements_sorted 0) - gained ))
|--
  “ ((gained + (Znth i gains_sorted 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_5_split_goal_2 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full gain n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
  **  ((( &( "start" ) )) # Int64  |-> ((Znth i requirements_sorted 0) - gained ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> gained)
  **  ((( &( "need" ) )) # Int64  |-> ((Znth i requirements_sorted 0) - gained ))
|--
  “ ((INT64_MIN) <= (gained + (Znth i gains_sorted 0) )) ”
.

Definition solver_safety_wit_6 :=
(
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full gain n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
  **  ((( &( "start" ) )) # Int64  |-> ((Znth i requirements_sorted 0) - gained ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> gained)
  **  ((( &( "need" ) )) # Int64  |-> need)
|--
  “ ((gained + (Znth i gains_sorted 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (gained + (Znth i gains_sorted 0) )) ”
) \/
(
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full gain n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
  **  ((( &( "start" ) )) # Int64  |-> ((Znth i requirements_sorted 0) - gained ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> gained)
  **  ((( &( "need" ) )) # Int64  |-> need)
|--
  “ ((gained + (Znth i gains_sorted 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (gained + (Znth i gains_sorted 0) )) ”
).

Definition solver_safety_wit_6_split_goal_1 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full gain n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
  **  ((( &( "start" ) )) # Int64  |-> ((Znth i requirements_sorted 0) - gained ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> gained)
  **  ((( &( "need" ) )) # Int64  |-> need)
|--
  “ ((gained + (Znth i gains_sorted 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_6_split_goal_2 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full gain n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
  **  ((( &( "start" ) )) # Int64  |-> ((Znth i requirements_sorted 0) - gained ))
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> gained)
  **  ((( &( "need" ) )) # Int64  |-> need)
|--
  “ ((INT64_MIN) <= (gained + (Znth i gains_sorted 0) )) ”
.

Definition solver_safety_wit_7 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full gain n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> (gained + (Znth i gains_sorted 0) ))
  **  ((( &( "need" ) )) # Int64  |-> ((Znth i requirements_sorted 0) - gained ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full gain n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> (gained + (Znth i gains_sorted 0) ))
  **  ((( &( "need" ) )) # Int64  |-> ((Znth i requirements_sorted 0) - gained ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full gain n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> (gained + (Znth i gains_sorted 0) ))
  **  ((( &( "need" ) )) # Int64  |-> need)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full gain n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
  **  ((( &( "req" ) )) # Ptr  |-> req)
  **  ((( &( "gain" ) )) # Ptr  |-> gain)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "gained" ) )) # Int64  |-> (gained + (Znth i gains_sorted 0) ))
  **  ((( &( "need" ) )) # Int64  |-> need)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after )) (PreH4 : (increasing requirements_after )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 < ((@Zlength Z) ((Znth i caves inhabitant)))) /\ (((@Zlength Z) ((Znth i caves inhabitant))) <= 100000)))) (PreH8 : (((@Zlength Z) ((concat (caves)))) <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) ((concat (caves)))))) -> ((1 <= (Znth k (concat (caves)) 0)) /\ ((Znth k (concat (caves)) 0) <= 1000000000)))) (PreH10 : (n = ((@Zlength (@list Z)) (caves)))) (PreH11 : (((@Zlength Z) (requirements)) = n)) (PreH12 : (((@Zlength Z) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains )),
  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
|--
  EX (requirements_sorted: (@list Z))  (gains_sorted: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength (@list Z)) (caves))) ”
  &&  “ (((@Zlength Z) (requirements_sorted)) = n) ”
  &&  “ (((@Zlength Z) (gains_sorted)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1000000001) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (gains_sorted))))) ”
  &&  “ (CaveInputBounds caves ) ”
  &&  “ (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted ) ”
  &&  “ (CaveSummaryBounds requirements_sorted gains_sorted ) ”
  &&  “ (GreedyNeed requirements_sorted gains_sorted 0 0 ) ”
  &&  (Int64Array.full req n requirements_sorted )
  **  (Int64Array.full gain n gains_sorted )
) \/
(
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after )) (PreH4 : (increasing requirements_after )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 < ((@Zlength Z) ((Znth i caves inhabitant)))) /\ (((@Zlength Z) ((Znth i caves inhabitant))) <= 100000)))) (PreH8 : (((@Zlength Z) ((concat (caves)))) <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) ((concat (caves)))))) -> ((1 <= (Znth k (concat (caves)) 0)) /\ ((Znth k (concat (caves)) 0) <= 1000000000)))) (PreH10 : (n = ((@Zlength (@list Z)) (caves)))) (PreH11 : (((@Zlength Z) (requirements)) = n)) (PreH12 : (((@Zlength Z) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains )),
  TT && emp 
|--
  “ (GreedyNeed requirements_after gains_after 0 0 ) ”
  &&  “ (CaveSummaryBounds requirements_after gains_after ) ”
  &&  “ (SortedCaveSummaries caves requirements gains requirements_after gains_after ) ”
  &&  “ (CaveInputBounds caves ) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (gains_after))))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after )) (PreH4 : (increasing requirements_after )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 < ((@Zlength Z) ((Znth i caves inhabitant)))) /\ (((@Zlength Z) ((Znth i caves inhabitant))) <= 100000)))) (PreH8 : (((@Zlength Z) ((concat (caves)))) <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) ((concat (caves)))))) -> ((1 <= (Znth k (concat (caves)) 0)) /\ ((Znth k (concat (caves)) 0) <= 1000000000)))) (PreH10 : (n = ((@Zlength (@list Z)) (caves)))) (PreH11 : (((@Zlength Z) (requirements)) = n)) (PreH12 : (((@Zlength Z) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains )),
  (GreedyNeed requirements_after gains_after 0 0 )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after )) (PreH4 : (increasing requirements_after )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 < ((@Zlength Z) ((Znth i caves inhabitant)))) /\ (((@Zlength Z) ((Znth i caves inhabitant))) <= 100000)))) (PreH8 : (((@Zlength Z) ((concat (caves)))) <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) ((concat (caves)))))) -> ((1 <= (Znth k (concat (caves)) 0)) /\ ((Znth k (concat (caves)) 0) <= 1000000000)))) (PreH10 : (n = ((@Zlength (@list Z)) (caves)))) (PreH11 : (((@Zlength Z) (requirements)) = n)) (PreH12 : (((@Zlength Z) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains )),
  (CaveSummaryBounds requirements_after gains_after )
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after )) (PreH4 : (increasing requirements_after )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 < ((@Zlength Z) ((Znth i caves inhabitant)))) /\ (((@Zlength Z) ((Znth i caves inhabitant))) <= 100000)))) (PreH8 : (((@Zlength Z) ((concat (caves)))) <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) ((concat (caves)))))) -> ((1 <= (Znth k (concat (caves)) 0)) /\ ((Znth k (concat (caves)) 0) <= 1000000000)))) (PreH10 : (n = ((@Zlength (@list Z)) (caves)))) (PreH11 : (((@Zlength Z) (requirements)) = n)) (PreH12 : (((@Zlength Z) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains )),
  (SortedCaveSummaries caves requirements gains requirements_after gains_after )
.

Definition solver_entail_wit_1_split_goal_4 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after )) (PreH4 : (increasing requirements_after )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 < ((@Zlength Z) ((Znth i caves inhabitant)))) /\ (((@Zlength Z) ((Znth i caves inhabitant))) <= 100000)))) (PreH8 : (((@Zlength Z) ((concat (caves)))) <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) ((concat (caves)))))) -> ((1 <= (Znth k (concat (caves)) 0)) /\ ((Znth k (concat (caves)) 0) <= 1000000000)))) (PreH10 : (n = ((@Zlength (@list Z)) (caves)))) (PreH11 : (((@Zlength Z) (requirements)) = n)) (PreH12 : (((@Zlength Z) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains )),
  (CaveInputBounds caves )
.

Definition solver_entail_wit_1_split_goal_5 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (requirements_after)) = n)) (PreH2 : (((@Zlength Z) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after )) (PreH4 : (increasing requirements_after )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 < ((@Zlength Z) ((Znth i caves inhabitant)))) /\ (((@Zlength Z) ((Znth i caves inhabitant))) <= 100000)))) (PreH8 : (((@Zlength Z) ((concat (caves)))) <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) ((concat (caves)))))) -> ((1 <= (Znth k (concat (caves)) 0)) /\ ((Znth k (concat (caves)) 0) <= 1000000000)))) (PreH10 : (n = ((@Zlength (@list Z)) (caves)))) (PreH11 : (((@Zlength Z) (requirements)) = n)) (PreH12 : (((@Zlength Z) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains )),
  (0 = (sum (((@sublist Z) (0) (0) (gains_after)))))
.

Definition solver_entail_wit_2_1 :=
(
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full gain n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
|--
  EX (requirements_sorted_2: (@list Z))  (gains_sorted_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength (@list Z)) (caves))) ”
  &&  “ (((@Zlength Z) (requirements_sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_sorted_2)) = n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (gained + (Znth i gains_sorted 0) )) ”
  &&  “ ((gained + (Znth i gains_sorted 0) ) <= 100000) ”
  &&  “ (0 <= ((Znth i requirements_sorted 0) - gained )) ”
  &&  “ (((Znth i requirements_sorted 0) - gained ) <= 1000000001) ”
  &&  “ ((gained + (Znth i gains_sorted 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (gains_sorted_2))))) ”
  &&  “ (CaveInputBounds caves ) ”
  &&  “ (SortedCaveSummaries caves requirements gains requirements_sorted_2 gains_sorted_2 ) ”
  &&  “ (CaveSummaryBounds requirements_sorted_2 gains_sorted_2 ) ”
  &&  “ (GreedyNeed requirements_sorted_2 gains_sorted_2 (i + 1 ) ((Znth i requirements_sorted 0) - gained ) ) ”
  &&  (Int64Array.full req n requirements_sorted_2 )
  **  (Int64Array.full gain n gains_sorted_2 )
) \/
(
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  TT && emp 
|--
  “ (GreedyNeed requirements_sorted gains_sorted (i + 1 ) ((Znth i requirements_sorted 0) - gained ) ) ”
  &&  “ ((gained + (Znth i gains_sorted 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (gains_sorted))))) ”
  &&  “ (((Znth i requirements_sorted 0) - gained ) <= 1000000001) ”
  &&  “ ((gained + (Znth i gains_sorted 0) ) <= 100000) ”
  &&  “ (0 <= (gained + (Znth i gains_sorted 0) )) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (GreedyNeed requirements_sorted gains_sorted (i + 1 ) ((Znth i requirements_sorted 0) - gained ) )
.

Definition solver_entail_wit_2_1_split_goal_2 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  ((gained + (Znth i gains_sorted 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (gains_sorted)))))
.

Definition solver_entail_wit_2_1_split_goal_3 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (((Znth i requirements_sorted 0) - gained ) <= 1000000001)
.

Definition solver_entail_wit_2_1_split_goal_4 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  ((gained + (Znth i gains_sorted 0) ) <= 100000)
.

Definition solver_entail_wit_2_1_split_goal_5 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (0 <= (gained + (Znth i gains_sorted 0) ))
.

Definition solver_entail_wit_2_2 :=
(
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full gain n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
|--
  EX (requirements_sorted_2: (@list Z))  (gains_sorted_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength (@list Z)) (caves))) ”
  &&  “ (((@Zlength Z) (requirements_sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (gains_sorted_2)) = n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (gained + (Znth i gains_sorted 0) )) ”
  &&  “ ((gained + (Znth i gains_sorted 0) ) <= 100000) ”
  &&  “ (0 <= need) ”
  &&  “ (need <= 1000000001) ”
  &&  “ ((gained + (Znth i gains_sorted 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (gains_sorted_2))))) ”
  &&  “ (CaveInputBounds caves ) ”
  &&  “ (SortedCaveSummaries caves requirements gains requirements_sorted_2 gains_sorted_2 ) ”
  &&  “ (CaveSummaryBounds requirements_sorted_2 gains_sorted_2 ) ”
  &&  “ (GreedyNeed requirements_sorted_2 gains_sorted_2 (i + 1 ) need ) ”
  &&  (Int64Array.full req n requirements_sorted_2 )
  **  (Int64Array.full gain n gains_sorted_2 )
) \/
(
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  TT && emp 
|--
  “ (GreedyNeed requirements_sorted gains_sorted (i + 1 ) need ) ”
  &&  “ ((gained + (Znth i gains_sorted 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (gains_sorted))))) ”
  &&  “ ((gained + (Znth i gains_sorted 0) ) <= 100000) ”
  &&  “ (0 <= (gained + (Znth i gains_sorted 0) )) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (GreedyNeed requirements_sorted gains_sorted (i + 1 ) need )
.

Definition solver_entail_wit_2_2_split_goal_2 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  ((gained + (Znth i gains_sorted 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (gains_sorted)))))
.

Definition solver_entail_wit_2_2_split_goal_3 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  ((gained + (Znth i gains_sorted 0) ) <= 100000)
.

Definition solver_entail_wit_2_2_split_goal_4 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (0 <= (gained + (Znth i gains_sorted 0) ))
.

Definition solver_entail_wit_3 :=
(
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (@list Z)) (caves)))) (PreH5 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Z) (gains_sorted)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : (0 <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves )) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need )),
  ((( &( "gained" ) )) # Int64  |-> gained)
  **  (Int64Array.full req n requirements_sorted )
  **  (Int64Array.full gain n gains_sorted )
|--
  EX (requirements_after: (@list Z))  (gains_after: (@list Z)) ,
  “ (Spec caves need ) ”
  &&  “ (((@Zlength Z) (requirements_after)) = n) ”
  &&  “ (((@Zlength Z) (gains_after)) = n) ”
  &&  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
  **  ((( &( "gained" ) )) # Int64  |->_)
) \/
(
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (@list Z)) (caves)))) (PreH5 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Z) (gains_sorted)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : (0 <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves )) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need )),
  TT && emp 
|--
  “ (Spec caves need ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (@list Z)) (caves)))) (PreH5 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Z) (gains_sorted)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : (0 <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves )) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Spec caves need )
.

Definition solver_return_wit_1 :=
forall (caves: (@list (@list Z))) (req: Z) (gain: Z) (n: Z) (need: Z) (requirements_after: (@list Z)) (gains_after: (@list Z))  (PreH1 : (Spec caves need )) (PreH2 : (((@Zlength Z) (requirements_after)) = n)) (PreH3 : (((@Zlength Z) (gains_after)) = n)),
  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )
|--
  EX (req_after: (@list Z))  (gain_after: (@list Z)) ,
  “ (Spec caves need ) ”
  &&  “ (((@Zlength Z) (req_after)) = n) ”
  &&  “ (((@Zlength Z) (gain_after)) = n) ”
  &&  (Int64Array.full req n req_after )
  **  (Int64Array.full gain n gain_after )
.

Definition solver_partial_solve_wit_1 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 < ((@Zlength Z) ((Znth i caves inhabitant)))) /\ (((@Zlength Z) ((Znth i caves inhabitant))) <= 100000)))) (PreH4 : (((@Zlength Z) ((concat (caves)))) <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) ((concat (caves)))))) -> ((1 <= (Znth k (concat (caves)) 0)) /\ ((Znth k (concat (caves)) 0) <= 1000000000)))) (PreH6 : (n = ((@Zlength (@list Z)) (caves)))) (PreH7 : (((@Zlength Z) (requirements)) = n)) (PreH8 : (((@Zlength Z) (gains)) = n)) (PreH9 : (CaveSummaryBridge caves requirements gains )),
  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 < ((@Zlength Z) ((Znth i caves inhabitant)))) /\ (((@Zlength Z) ((Znth i caves inhabitant))) <= 100000))) ”
  &&  “ (((@Zlength Z) ((concat (caves)))) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) ((concat (caves)))))) -> ((1 <= (Znth k (concat (caves)) 0)) /\ ((Znth k (concat (caves)) 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength (@list Z)) (caves))) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (CaveSummaryBridge caves requirements gains ) ”
  &&  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )
.

Definition solver_partial_solve_wit_2 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (@list Z)) (caves)))) (PreH5 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Z) (gains_sorted)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : (0 <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves )) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full req n requirements_sorted )
  **  (Int64Array.full gain n gains_sorted )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength (@list Z)) (caves))) ”
  &&  “ (((@Zlength Z) (requirements_sorted)) = n) ”
  &&  “ (((@Zlength Z) (gains_sorted)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= gained) ”
  &&  “ (gained <= 100000) ”
  &&  “ (0 <= need) ”
  &&  “ (need <= 1000000001) ”
  &&  “ (gained = (sum (((@sublist Z) (0) (i) (gains_sorted))))) ”
  &&  “ (CaveInputBounds caves ) ”
  &&  “ (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted ) ”
  &&  “ (CaveSummaryBounds requirements_sorted gains_sorted ) ”
  &&  “ (GreedyNeed requirements_sorted gains_sorted i need ) ”
  &&  (((req + (i * sizeof(INT64)))) # Int64  |-> (Znth i requirements_sorted 0))
  **  (Int64Array.missing_i req i 0 n requirements_sorted )
  **  (Int64Array.full gain n gains_sorted )
.

Definition solver_partial_solve_wit_3 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full req n requirements_sorted )
  **  (Int64Array.full gain n gains_sorted )
|--
  “ (((Znth i requirements_sorted 0) - gained ) > need) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength (@list Z)) (caves))) ”
  &&  “ (((@Zlength Z) (requirements_sorted)) = n) ”
  &&  “ (((@Zlength Z) (gains_sorted)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= gained) ”
  &&  “ (gained <= 100000) ”
  &&  “ (0 <= need) ”
  &&  “ (need <= 1000000001) ”
  &&  “ (gained = (sum (((@sublist Z) (0) (i) (gains_sorted))))) ”
  &&  “ (CaveInputBounds caves ) ”
  &&  “ (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted ) ”
  &&  “ (CaveSummaryBounds requirements_sorted gains_sorted ) ”
  &&  “ (GreedyNeed requirements_sorted gains_sorted i need ) ”
  &&  (((gain + (i * sizeof(INT64)))) # Int64  |-> (Znth i gains_sorted 0))
  **  (Int64Array.missing_i gain i 0 n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
.

Definition solver_partial_solve_wit_4 :=
forall (caves: (@list (@list Z))) (requirements: (@list Z)) (gains: (@list Z)) (req: Z) (gain: Z) (n: Z) (requirements_sorted: (@list Z)) (gains_sorted: (@list Z)) (i: Z) (gained: Z) (need: Z)  (PreH1 : (((Znth i requirements_sorted 0) - gained ) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (@list Z)) (caves)))) (PreH6 : (((@Zlength Z) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Z) (gains_sorted)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : (0 <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Z) (0) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves )) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted )) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted )) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need )),
  (Int64Array.full req n requirements_sorted )
  **  (Int64Array.full gain n gains_sorted )
|--
  “ (((Znth i requirements_sorted 0) - gained ) <= need) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength (@list Z)) (caves))) ”
  &&  “ (((@Zlength Z) (requirements_sorted)) = n) ”
  &&  “ (((@Zlength Z) (gains_sorted)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= gained) ”
  &&  “ (gained <= 100000) ”
  &&  “ (0 <= need) ”
  &&  “ (need <= 1000000001) ”
  &&  “ (gained = (sum (((@sublist Z) (0) (i) (gains_sorted))))) ”
  &&  “ (CaveInputBounds caves ) ”
  &&  “ (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted ) ”
  &&  “ (CaveSummaryBounds requirements_sorted gains_sorted ) ”
  &&  “ (GreedyNeed requirements_sorted gains_sorted i need ) ”
  &&  (((gain + (i * sizeof(INT64)))) # Int64  |-> (Znth i gains_sorted 0))
  **  (Int64Array.missing_i gain i 0 n gains_sorted )
  **  (Int64Array.full req n requirements_sorted )
.

Module Type VC_Correct.


Axiom proof_of_sift_caves_safety_wit_1 : sift_caves_safety_wit_1.
Axiom proof_of_sift_caves_safety_wit_2 : sift_caves_safety_wit_2.
Axiom proof_of_sift_caves_safety_wit_3 : sift_caves_safety_wit_3.
Axiom proof_of_sift_caves_safety_wit_4 : sift_caves_safety_wit_4.
Axiom proof_of_sift_caves_safety_wit_5 : sift_caves_safety_wit_5.
Axiom proof_of_sift_caves_safety_wit_6 : sift_caves_safety_wit_6.
Axiom proof_of_sift_caves_safety_wit_7 : sift_caves_safety_wit_7.
Axiom proof_of_sift_caves_safety_wit_8 : sift_caves_safety_wit_8.
Axiom proof_of_sift_caves_safety_wit_9 : sift_caves_safety_wit_9.
Axiom proof_of_sift_caves_safety_wit_10 : sift_caves_safety_wit_10.
Axiom proof_of_sift_caves_safety_wit_11 : sift_caves_safety_wit_11.
Axiom proof_of_sift_caves_safety_wit_12 : sift_caves_safety_wit_12.
Axiom proof_of_sift_caves_safety_wit_13 : sift_caves_safety_wit_13.
Axiom proof_of_sift_caves_safety_wit_14 : sift_caves_safety_wit_14.
Axiom proof_of_sift_caves_safety_wit_15 : sift_caves_safety_wit_15.
Axiom proof_of_sift_caves_safety_wit_16 : sift_caves_safety_wit_16.
Axiom proof_of_sift_caves_safety_wit_17 : sift_caves_safety_wit_17.
Axiom proof_of_sift_caves_safety_wit_18 : sift_caves_safety_wit_18.
Axiom proof_of_sift_caves_safety_wit_19 : sift_caves_safety_wit_19.
Axiom proof_of_sift_caves_safety_wit_20 : sift_caves_safety_wit_20.
Axiom proof_of_sift_caves_safety_wit_21 : sift_caves_safety_wit_21.
Axiom proof_of_sift_caves_safety_wit_22 : sift_caves_safety_wit_22.
Axiom proof_of_sift_caves_safety_wit_23 : sift_caves_safety_wit_23.
Axiom proof_of_sift_caves_safety_wit_24 : sift_caves_safety_wit_24.
Axiom proof_of_sift_caves_safety_wit_25 : sift_caves_safety_wit_25.
Axiom proof_of_sift_caves_safety_wit_26 : sift_caves_safety_wit_26.
Axiom proof_of_sift_caves_safety_wit_27 : sift_caves_safety_wit_27.
Axiom proof_of_sift_caves_safety_wit_28 : sift_caves_safety_wit_28.
Axiom proof_of_sift_caves_entail_wit_1 : sift_caves_entail_wit_1.
Axiom proof_of_sift_caves_entail_wit_2_1 : sift_caves_entail_wit_2_1.
Axiom proof_of_sift_caves_entail_wit_2_2 : sift_caves_entail_wit_2_2.
Axiom proof_of_sift_caves_entail_wit_2_3 : sift_caves_entail_wit_2_3.
Axiom proof_of_sift_caves_entail_wit_2_4 : sift_caves_entail_wit_2_4.
Axiom proof_of_sift_caves_entail_wit_2_5 : sift_caves_entail_wit_2_5.
Axiom proof_of_sift_caves_entail_wit_2_6 : sift_caves_entail_wit_2_6.
Axiom proof_of_sift_caves_entail_wit_3_1 : sift_caves_entail_wit_3_1.
Axiom proof_of_sift_caves_entail_wit_3_2 : sift_caves_entail_wit_3_2.
Axiom proof_of_sift_caves_entail_wit_4_1 : sift_caves_entail_wit_4_1.
Axiom proof_of_sift_caves_entail_wit_4_2 : sift_caves_entail_wit_4_2.
Axiom proof_of_sift_caves_return_wit_1 : sift_caves_return_wit_1.
Axiom proof_of_sift_caves_return_wit_2 : sift_caves_return_wit_2.
Axiom proof_of_sift_caves_return_wit_3 : sift_caves_return_wit_3.
Axiom proof_of_sift_caves_return_wit_4 : sift_caves_return_wit_4.
Axiom proof_of_sift_caves_partial_solve_wit_1 : sift_caves_partial_solve_wit_1.
Axiom proof_of_sift_caves_partial_solve_wit_2 : sift_caves_partial_solve_wit_2.
Axiom proof_of_sift_caves_partial_solve_wit_3 : sift_caves_partial_solve_wit_3.
Axiom proof_of_sift_caves_partial_solve_wit_4 : sift_caves_partial_solve_wit_4.
Axiom proof_of_sift_caves_partial_solve_wit_5 : sift_caves_partial_solve_wit_5.
Axiom proof_of_sift_caves_partial_solve_wit_6 : sift_caves_partial_solve_wit_6.
Axiom proof_of_sift_caves_partial_solve_wit_7 : sift_caves_partial_solve_wit_7.
Axiom proof_of_sift_caves_partial_solve_wit_8 : sift_caves_partial_solve_wit_8.
Axiom proof_of_sift_caves_partial_solve_wit_9 : sift_caves_partial_solve_wit_9.
Axiom proof_of_sift_caves_partial_solve_wit_10 : sift_caves_partial_solve_wit_10.
Axiom proof_of_sift_caves_partial_solve_wit_11 : sift_caves_partial_solve_wit_11.
Axiom proof_of_sift_caves_partial_solve_wit_12 : sift_caves_partial_solve_wit_12.
Axiom proof_of_sift_caves_partial_solve_wit_13 : sift_caves_partial_solve_wit_13.
Axiom proof_of_sift_caves_partial_solve_wit_14 : sift_caves_partial_solve_wit_14.
Axiom proof_of_sift_caves_partial_solve_wit_15 : sift_caves_partial_solve_wit_15.
Axiom proof_of_sift_caves_partial_solve_wit_16 : sift_caves_partial_solve_wit_16.
Axiom proof_of_sift_caves_partial_solve_wit_17 : sift_caves_partial_solve_wit_17.
Axiom proof_of_sift_caves_partial_solve_wit_18 : sift_caves_partial_solve_wit_18.
Axiom proof_of_sift_caves_partial_solve_wit_19 : sift_caves_partial_solve_wit_19.
Axiom proof_of_sift_caves_partial_solve_wit_20 : sift_caves_partial_solve_wit_20.
Axiom proof_of_sift_caves_partial_solve_wit_21 : sift_caves_partial_solve_wit_21.
Axiom proof_of_sift_caves_partial_solve_wit_22 : sift_caves_partial_solve_wit_22.
Axiom proof_of_sift_caves_partial_solve_wit_23 : sift_caves_partial_solve_wit_23.
Axiom proof_of_sift_caves_partial_solve_wit_24 : sift_caves_partial_solve_wit_24.
Axiom proof_of_sort_caves_safety_wit_1 : sort_caves_safety_wit_1.
Axiom proof_of_sort_caves_safety_wit_2 : sort_caves_safety_wit_2.
Axiom proof_of_sort_caves_safety_wit_3 : sort_caves_safety_wit_3.
Axiom proof_of_sort_caves_safety_wit_4 : sort_caves_safety_wit_4.
Axiom proof_of_sort_caves_safety_wit_5 : sort_caves_safety_wit_5.
Axiom proof_of_sort_caves_safety_wit_6 : sort_caves_safety_wit_6.
Axiom proof_of_sort_caves_safety_wit_7 : sort_caves_safety_wit_7.
Axiom proof_of_sort_caves_safety_wit_8 : sort_caves_safety_wit_8.
Axiom proof_of_sort_caves_safety_wit_9 : sort_caves_safety_wit_9.
Axiom proof_of_sort_caves_safety_wit_10 : sort_caves_safety_wit_10.
Axiom proof_of_sort_caves_safety_wit_11 : sort_caves_safety_wit_11.
Axiom proof_of_sort_caves_safety_wit_12 : sort_caves_safety_wit_12.
Axiom proof_of_sort_caves_safety_wit_13 : sort_caves_safety_wit_13.
Axiom proof_of_sort_caves_safety_wit_14 : sort_caves_safety_wit_14.
Axiom proof_of_sort_caves_safety_wit_15 : sort_caves_safety_wit_15.
Axiom proof_of_sort_caves_safety_wit_16 : sort_caves_safety_wit_16.
Axiom proof_of_sort_caves_safety_wit_17 : sort_caves_safety_wit_17.
Axiom proof_of_sort_caves_safety_wit_18 : sort_caves_safety_wit_18.
Axiom proof_of_sort_caves_safety_wit_19 : sort_caves_safety_wit_19.
Axiom proof_of_sort_caves_safety_wit_20 : sort_caves_safety_wit_20.
Axiom proof_of_sort_caves_safety_wit_21 : sort_caves_safety_wit_21.
Axiom proof_of_sort_caves_entail_wit_1 : sort_caves_entail_wit_1.
Axiom proof_of_sort_caves_entail_wit_2 : sort_caves_entail_wit_2.
Axiom proof_of_sort_caves_entail_wit_3 : sort_caves_entail_wit_3.
Axiom proof_of_sort_caves_entail_wit_4 : sort_caves_entail_wit_4.
Axiom proof_of_sort_caves_entail_wit_5 : sort_caves_entail_wit_5.
Axiom proof_of_sort_caves_entail_wit_6 : sort_caves_entail_wit_6.
Axiom proof_of_sort_caves_return_wit_1 : sort_caves_return_wit_1.
Axiom proof_of_sort_caves_partial_solve_wit_1_pure : sort_caves_partial_solve_wit_1_pure.
Axiom proof_of_sort_caves_partial_solve_wit_1 : sort_caves_partial_solve_wit_1.
Axiom proof_of_sort_caves_partial_solve_wit_2 : sort_caves_partial_solve_wit_2.
Axiom proof_of_sort_caves_partial_solve_wit_3 : sort_caves_partial_solve_wit_3.
Axiom proof_of_sort_caves_partial_solve_wit_4 : sort_caves_partial_solve_wit_4.
Axiom proof_of_sort_caves_partial_solve_wit_5 : sort_caves_partial_solve_wit_5.
Axiom proof_of_sort_caves_partial_solve_wit_6 : sort_caves_partial_solve_wit_6.
Axiom proof_of_sort_caves_partial_solve_wit_7 : sort_caves_partial_solve_wit_7.
Axiom proof_of_sort_caves_partial_solve_wit_8 : sort_caves_partial_solve_wit_8.
Axiom proof_of_sort_caves_partial_solve_wit_9 : sort_caves_partial_solve_wit_9.
Axiom proof_of_sort_caves_partial_solve_wit_10 : sort_caves_partial_solve_wit_10.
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.

End VC_Correct.
