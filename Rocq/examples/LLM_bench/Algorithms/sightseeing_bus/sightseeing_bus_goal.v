From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_lib.
Local Open Scope sac.

Module Specs.
Module solve.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (dist: (@list Z)),
ALL (times: (@list Z)),
ALL (origins: (@list Z)),
ALL (destinations: (@list Z)),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as m), ((_ as k), ((_ as d), ((_ as t), ((_ as a), (_ as b))))))) =>
  (“ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )))
  (fun '((_ as n), ((_ as m), ((_ as k), ((_ as d), ((_ as t), ((_ as a), (_ as b))))))) retval =>
  (EX (final_dist: (@list Z)) ,
  “ (SightseeingMinimumTotal n m k dist times origins destinations retval ) ”
  &&  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )))
  F.
End solve.
End Specs.

Module FnPtrSpec.
Module solve.
Definition default : Assertion :=
  func_ptr_spec ( &( "solve" ) ) Specs.solve.default.
End solve.
End FnPtrSpec.

(*----- Function solve -----*)

Definition solve_safety_wit_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z)  (PreH1 : (0 <= k)) (PreH2 : (k <= 100000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 10000)) (PreH7 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH8 : (((@Zlength Z) (times)) = m)) (PreH9 : (((@Zlength Z) (origins)) = m)) (PreH10 : (((@Zlength Z) (destinations)) = m)) (PreH11 : ((@Forall Z) (Z.le (0)) dist )) (PreH12 : ((@Forall Z) (Z.ge (100)) dist )) (PreH13 : ((@Forall Z) (Z.le (0)) times )) (PreH14 : ((@Forall Z) (Z.ge (100000)) times )) (PreH15 : ((@Forall Z) (Z.le (1)) origins )) (PreH16 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH17 : ((@Forall2 Z Z) Z.lt origins destinations )),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "arr" ) ) 1000 )
  **  (IntArray.undef_full ( &( "off" ) ) 1000 )
  **  (IntArray.undef_full ( &( "late" ) ) 1000 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.seg ( &( "late" ) ) 0 i latest_prefix )
  **  (IntArray.undef_seg ( &( "late" ) ) i n )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.seg ( &( "off" ) ) 0 i counts_prefix )
  **  (IntArray.undef_seg ( &( "off" ) ) i n )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  (IntArray.seg ( &( "late" ) ) 0 (i + 1 ) ((@app Z) (latest_prefix) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "late" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.seg ( &( "off" ) ) 0 i counts_prefix )
  **  (IntArray.undef_seg ( &( "off" ) ) i n )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_4 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  (IntArray.seg ( &( "off" ) ) 0 (i + 1 ) ((@app Z) (counts_prefix) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "off" ) ) (i + 1 ) n )
  **  (IntArray.seg ( &( "late" ) ) 0 (i + 1 ) ((@app Z) (latest_prefix) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "late" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_5 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  (IntArray.seg ( &( "off" ) ) 0 (i + 1 ) ((@app Z) (counts_prefix) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "off" ) ) (i + 1 ) n )
  **  (IntArray.seg ( &( "late" ) ) 0 (i + 1 ) ((@app Z) (latest_prefix) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "late" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_6 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.seg ( &( "late" ) ) 0 i latest_prefix )
  **  (IntArray.undef_seg ( &( "late" ) ) i n )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.seg ( &( "off" ) ) 0 i counts_prefix )
  **  (IntArray.undef_seg ( &( "off" ) ) i n )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_7 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full a m origins )
  **  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth i origins 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i origins 0) - 1 )) ”
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full a m origins )
  **  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth i origins 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i origins 0) - 1 )) ”
).

Definition solve_safety_wit_7_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full a m origins )
  **  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth i origins 0) - 1 ) <= INT_MAX) ”
.

Definition solve_safety_wit_7_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full a m origins )
  **  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((INT_MIN) <= ((Znth i origins 0) - 1 )) ”
.

Definition solve_safety_wit_8 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full a m origins )
  **  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_9 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full b m destinations )
  **  ((( &( "y" ) )) # Int  |->_)
  **  (IntArray.full a m origins )
  **  ((( &( "x" ) )) # Int  |-> ((Znth i origins 0) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth i destinations 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i destinations 0) - 1 )) ”
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full b m destinations )
  **  ((( &( "y" ) )) # Int  |->_)
  **  (IntArray.full a m origins )
  **  ((( &( "x" ) )) # Int  |-> ((Znth i origins 0) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth i destinations 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i destinations 0) - 1 )) ”
).

Definition solve_safety_wit_9_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full b m destinations )
  **  ((( &( "y" ) )) # Int  |->_)
  **  (IntArray.full a m origins )
  **  ((( &( "x" ) )) # Int  |-> ((Znth i origins 0) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth i destinations 0) - 1 ) <= INT_MAX) ”
.

Definition solve_safety_wit_9_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full b m destinations )
  **  ((( &( "y" ) )) # Int  |->_)
  **  (IntArray.full a m origins )
  **  ((( &( "x" ) )) # Int  |-> ((Znth i origins 0) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((INT_MIN) <= ((Znth i destinations 0) - 1 )) ”
.

Definition solve_safety_wit_10 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full b m destinations )
  **  ((( &( "y" ) )) # Int  |->_)
  **  (IntArray.full a m origins )
  **  ((( &( "x" ) )) # Int  |-> ((Znth i origins 0) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_11 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full ( &( "late" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) )
  **  (IntArray.full t m times )
  **  ((( &( "x" ) )) # Int  |-> (((@Znth Z) (i) (origins) (0)) - 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> (((@Znth Z) (i) (destinations) (0)) - 1 ))
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) ”
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full ( &( "late" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) )
  **  (IntArray.full t m times )
  **  ((( &( "x" ) )) # Int  |-> (((@Znth Z) (i) (origins) (0)) - 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> (((@Znth Z) (i) (destinations) (0)) - 1 ))
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) ”
).

Definition solve_safety_wit_11_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full ( &( "late" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) )
  **  (IntArray.full t m times )
  **  ((( &( "x" ) )) # Int  |-> (((@Znth Z) (i) (origins) (0)) - 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> (((@Znth Z) (i) (destinations) (0)) - 1 ))
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 ) <= INT_MAX) ”
.

Definition solve_safety_wit_11_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full ( &( "late" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) )
  **  (IntArray.full t m times )
  **  ((( &( "x" ) )) # Int  |-> (((@Znth Z) (i) (origins) (0)) - 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> (((@Znth Z) (i) (destinations) (0)) - 1 ))
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((INT_MIN) <= ((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) ”
.

Definition solve_safety_wit_12 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full ( &( "late" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) )
  **  (IntArray.full t m times )
  **  ((( &( "x" ) )) # Int  |-> (((@Znth Z) (i) (origins) (0)) - 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> (((@Znth Z) (i) (destinations) (0)) - 1 ))
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_13 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  ((( &( "x" ) )) # Int  |-> (((@Znth Z) (i) (origins) (0)) - 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> (((@Znth Z) (i) (destinations) (0)) - 1 ))
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) ”
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  ((( &( "x" ) )) # Int  |-> (((@Znth Z) (i) (origins) (0)) - 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> (((@Znth Z) (i) (destinations) (0)) - 1 ))
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) ”
).

Definition solve_safety_wit_13_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  ((( &( "x" ) )) # Int  |-> (((@Znth Z) (i) (origins) (0)) - 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> (((@Znth Z) (i) (destinations) (0)) - 1 ))
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 ) <= INT_MAX) ”
.

Definition solve_safety_wit_13_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  ((( &( "x" ) )) # Int  |-> (((@Znth Z) (i) (origins) (0)) - 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> (((@Znth Z) (i) (destinations) (0)) - 1 ))
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((INT_MIN) <= ((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) ”
.

Definition solve_safety_wit_14 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  ((( &( "x" ) )) # Int  |-> (((@Znth Z) (i) (origins) (0)) - 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> (((@Znth Z) (i) (destinations) (0)) - 1 ))
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_15 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full ( &( "late" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) )
  **  (IntArray.full t m times )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_16 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full ( &( "late" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) )
  **  (IntArray.full t m times )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_17 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_18 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_19 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_20 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |-> 0)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_21 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : (cur >= (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= cur)) (PreH6 : (cur <= 200000)) (PreH7 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH8 : (2 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 10000)) (PreH12 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (times)) = m)) (PreH14 : (((@Zlength Z) (origins)) = m)) (PreH15 : (((@Zlength Z) (destinations)) = m)) (PreH16 : ((@Forall Z) (Z.le (0)) dist )) (PreH17 : ((@Forall Z) (Z.ge (100)) dist )) (PreH18 : ((@Forall Z) (Z.le (0)) times )) (PreH19 : ((@Forall Z) (Z.ge (100000)) times )) (PreH20 : ((@Forall Z) (Z.le (1)) origins )) (PreH21 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH22 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH23 : (0 <= k)) (PreH24 : (k <= 100000)) (PreH25 : (StationSummaryState n m times origins destinations latest counts )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_22 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : (cur < (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= cur)) (PreH6 : (cur <= 200000)) (PreH7 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH8 : (2 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 10000)) (PreH12 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (times)) = m)) (PreH14 : (((@Zlength Z) (origins)) = m)) (PreH15 : (((@Zlength Z) (destinations)) = m)) (PreH16 : ((@Forall Z) (Z.le (0)) dist )) (PreH17 : ((@Forall Z) (Z.ge (100)) dist )) (PreH18 : ((@Forall Z) (Z.le (0)) times )) (PreH19 : ((@Forall Z) (Z.ge (100000)) times )) (PreH20 : ((@Forall Z) (Z.le (1)) origins )) (PreH21 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH22 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH23 : (0 <= k)) (PreH24 : (k <= 100000)) (PreH25 : (StationSummaryState n m times origins destinations latest counts )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i latest 0))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_23 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : (cur < (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= cur)) (PreH6 : (cur <= 200000)) (PreH7 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH8 : (2 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 10000)) (PreH12 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (times)) = m)) (PreH14 : (((@Zlength Z) (origins)) = m)) (PreH15 : (((@Zlength Z) (destinations)) = m)) (PreH16 : ((@Forall Z) (Z.le (0)) dist )) (PreH17 : ((@Forall Z) (Z.ge (100)) dist )) (PreH18 : ((@Forall Z) (Z.le (0)) times )) (PreH19 : ((@Forall Z) (Z.ge (100000)) times )) (PreH20 : ((@Forall Z) (Z.le (1)) origins )) (PreH21 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH22 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH23 : (0 <= k)) (PreH24 : (k <= 100000)) (PreH25 : (StationSummaryState n m times origins destinations latest counts )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i latest 0))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_24 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : (cur >= (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= cur)) (PreH6 : (cur <= 200000)) (PreH7 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH8 : (2 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 10000)) (PreH12 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (times)) = m)) (PreH14 : (((@Zlength Z) (origins)) = m)) (PreH15 : (((@Zlength Z) (destinations)) = m)) (PreH16 : ((@Forall Z) (Z.le (0)) dist )) (PreH17 : ((@Forall Z) (Z.ge (100)) dist )) (PreH18 : ((@Forall Z) (Z.le (0)) times )) (PreH19 : ((@Forall Z) (Z.ge (100000)) times )) (PreH20 : ((@Forall Z) (Z.le (1)) origins )) (PreH21 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH22 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH23 : (0 <= k)) (PreH24 : (k <= 100000)) (PreH25 : (StationSummaryState n m times origins destinations latest counts )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_25 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i latest 0))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth i latest 0) + (Znth i dist 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i latest 0) + (Znth i dist 0) )) ”
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i latest 0))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth i latest 0) + (Znth i dist 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i latest 0) + (Znth i dist 0) )) ”
).

Definition solve_safety_wit_25_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i latest 0))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth i latest 0) + (Znth i dist 0) ) <= INT_MAX) ”
.

Definition solve_safety_wit_25_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i latest 0))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((INT_MIN) <= ((Znth i latest 0) + (Znth i dist 0) )) ”
.

Definition solve_safety_wit_26 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((cur + (Znth i dist 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cur + (Znth i dist 0) )) ”
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((cur + (Znth i dist 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cur + (Znth i dist 0) )) ”
).

Definition solve_safety_wit_26_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((cur + (Znth i dist 0) ) <= INT_MAX) ”
.

Definition solve_safety_wit_26_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((INT_MIN) <= (cur + (Znth i dist 0) )) ”
.

Definition solve_safety_wit_27 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> ((Znth i latest 0) + (Znth i dist 0) ))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_28 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> ((Znth i latest 0) + (Znth i dist 0) ))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_29 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> (cur + (Znth i dist 0) ))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_30 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> (cur + (Znth i dist 0) ))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_31 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i latest 0))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_32 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i latest 0))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_33 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_34 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_35 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z)  (PreH1 : (0 <= k_2)) (PreH2 : (k_2 <= k)) (PreH3 : (k <= 100000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (latest)) = n)) (PreH21 : (((@Zlength Z) (counts)) = n)) (PreH22 : (((@Zlength Z) (arrivals)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH25 : ((@Forall Z) (Z.le (0)) latest )) (PreH26 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH27 : ((@Forall Z) (Z.le (0)) counts )) (PreH28 : ((@Forall Z) (Z.ge (m)) counts )) (PreH29 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH30 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_36 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z)  (PreH1 : (k_2 > 0)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (times)) = m)) (PreH11 : (((@Zlength Z) (origins)) = m)) (PreH12 : (((@Zlength Z) (destinations)) = m)) (PreH13 : ((@Forall Z) (Z.le (0)) dist )) (PreH14 : ((@Forall Z) (Z.ge (100)) dist )) (PreH15 : ((@Forall Z) (Z.le (0)) times )) (PreH16 : ((@Forall Z) (Z.ge (100000)) times )) (PreH17 : ((@Forall Z) (Z.le (1)) origins )) (PreH18 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH19 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH20 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : (((@Zlength Z) (arrivals)) = n)) (PreH24 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH31 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_37 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z)  (PreH1 : (k_2 > 0)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (times)) = m)) (PreH11 : (((@Zlength Z) (origins)) = m)) (PreH12 : (((@Zlength Z) (destinations)) = m)) (PreH13 : ((@Forall Z) (Z.le (0)) dist )) (PreH14 : ((@Forall Z) (Z.ge (100)) dist )) (PreH15 : ((@Forall Z) (Z.le (0)) times )) (PreH16 : ((@Forall Z) (Z.ge (100000)) times )) (PreH17 : ((@Forall Z) (Z.le (1)) origins )) (PreH18 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH19 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH20 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : (((@Zlength Z) (arrivals)) = n)) (PreH24 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH31 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solve_safety_wit_38 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z)  (PreH1 : (k_2 > 0)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (times)) = m)) (PreH11 : (((@Zlength Z) (origins)) = m)) (PreH12 : (((@Zlength Z) (destinations)) = m)) (PreH13 : ((@Forall Z) (Z.le (0)) dist )) (PreH14 : ((@Forall Z) (Z.ge (100)) dist )) (PreH15 : ((@Forall Z) (Z.le (0)) times )) (PreH16 : ((@Forall Z) (Z.ge (100000)) times )) (PreH17 : ((@Forall Z) (Z.le (1)) origins )) (PreH18 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH19 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH20 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : (((@Zlength Z) (arrivals)) = n)) (PreH24 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH31 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_39 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z)  (PreH1 : (k_2 > 0)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (times)) = m)) (PreH11 : (((@Zlength Z) (origins)) = m)) (PreH12 : (((@Zlength Z) (destinations)) = m)) (PreH13 : ((@Forall Z) (Z.le (0)) dist )) (PreH14 : ((@Forall Z) (Z.ge (100)) dist )) (PreH15 : ((@Forall Z) (Z.le (0)) times )) (PreH16 : ((@Forall Z) (Z.ge (100000)) times )) (PreH17 : ((@Forall Z) (Z.le (1)) origins )) (PreH18 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH19 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH20 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : (((@Zlength Z) (arrivals)) = n)) (PreH24 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH31 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "pos" ) )) # Int  |-> (-1))
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_40 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (0 < k_2)) (PreH2 : (k_2 <= k)) (PreH3 : (k <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (0 <= best)) (PreH7 : (best <= m)) (PreH8 : ((-1) <= pos)) (PreH9 : (pos < i)) (PreH10 : (2 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 10000)) (PreH14 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (times)) = m)) (PreH16 : (((@Zlength Z) (origins)) = m)) (PreH17 : (((@Zlength Z) (destinations)) = m)) (PreH18 : ((@Forall Z) (Z.le (0)) dist )) (PreH19 : ((@Forall Z) (Z.ge (100)) dist )) (PreH20 : ((@Forall Z) (Z.le (0)) times )) (PreH21 : ((@Forall Z) (Z.ge (100000)) times )) (PreH22 : ((@Forall Z) (Z.le (1)) origins )) (PreH23 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH24 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH25 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH26 : (((@Zlength Z) (latest)) = n)) (PreH27 : (((@Zlength Z) (counts)) = n)) (PreH28 : (((@Zlength Z) (arrivals)) = n)) (PreH29 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH30 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH31 : ((@Forall Z) (Z.le (0)) latest )) (PreH32 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH33 : ((@Forall Z) (Z.le (0)) counts )) (PreH34 : ((@Forall Z) (Z.ge (m)) counts )) (PreH35 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH36 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH37 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH38 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_41 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (0 < k_2)) (PreH2 : (k_2 <= k)) (PreH3 : (k <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (0 <= best)) (PreH7 : (best <= m)) (PreH8 : ((-1) <= pos)) (PreH9 : (pos < i)) (PreH10 : (2 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 10000)) (PreH14 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (times)) = m)) (PreH16 : (((@Zlength Z) (origins)) = m)) (PreH17 : (((@Zlength Z) (destinations)) = m)) (PreH18 : ((@Forall Z) (Z.le (0)) dist )) (PreH19 : ((@Forall Z) (Z.ge (100)) dist )) (PreH20 : ((@Forall Z) (Z.le (0)) times )) (PreH21 : ((@Forall Z) (Z.ge (100000)) times )) (PreH22 : ((@Forall Z) (Z.le (1)) origins )) (PreH23 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH24 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH25 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH26 : (((@Zlength Z) (latest)) = n)) (PreH27 : (((@Zlength Z) (counts)) = n)) (PreH28 : (((@Zlength Z) (arrivals)) = n)) (PreH29 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH30 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH31 : ((@Forall Z) (Z.le (0)) latest )) (PreH32 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH33 : ((@Forall Z) (Z.le (0)) counts )) (PreH34 : ((@Forall Z) (Z.ge (m)) counts )) (PreH35 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH36 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH37 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH38 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_42 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= best)) (PreH8 : (best <= m)) (PreH9 : ((-1) <= pos)) (PreH10 : (pos < i)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (latest)) = n)) (PreH28 : (((@Zlength Z) (counts)) = n)) (PreH29 : (((@Zlength Z) (arrivals)) = n)) (PreH30 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH31 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH32 : ((@Forall Z) (Z.le (0)) latest )) (PreH33 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH34 : ((@Forall Z) (Z.le (0)) counts )) (PreH35 : ((@Forall Z) (Z.ge (m)) counts )) (PreH36 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH37 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH38 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH39 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_43 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth i current_dist 0) > 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_44 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth i current_dist 0) > 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_45 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth i current_dist 0) > 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_46 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : (j < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : (0 <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : (((@Zlength Z) (arrivals)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH36 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH37 : ((@Forall Z) (Z.le (0)) latest )) (PreH38 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH39 : ((@Forall Z) (Z.le (0)) counts )) (PreH40 : ((@Forall Z) (Z.ge (m)) counts )) (PreH41 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH42 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((cnt + (Znth j counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cnt + (Znth j counts 0) )) ”
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : (j < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : (0 <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : (((@Zlength Z) (arrivals)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH36 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH37 : ((@Forall Z) (Z.le (0)) latest )) (PreH38 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH39 : ((@Forall Z) (Z.le (0)) counts )) (PreH40 : ((@Forall Z) (Z.ge (m)) counts )) (PreH41 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH42 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((cnt + (Znth j counts 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cnt + (Znth j counts 0) )) ”
).

Definition solve_safety_wit_46_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : (j < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : (0 <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : (((@Zlength Z) (arrivals)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH36 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH37 : ((@Forall Z) (Z.le (0)) latest )) (PreH38 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH39 : ((@Forall Z) (Z.le (0)) counts )) (PreH40 : ((@Forall Z) (Z.ge (m)) counts )) (PreH41 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH42 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((cnt + (Znth j counts 0) ) <= INT_MAX) ”
.

Definition solve_safety_wit_46_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : (j < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : (0 <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : (((@Zlength Z) (arrivals)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH36 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH37 : ((@Forall Z) (Z.le (0)) latest )) (PreH38 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH39 : ((@Forall Z) (Z.le (0)) counts )) (PreH40 : ((@Forall Z) (Z.ge (m)) counts )) (PreH41 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH42 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((INT_MIN) <= (cnt + (Znth j counts 0) )) ”
.

Definition solve_safety_wit_47 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth j arrivals 0) > (Znth j latest 0))) (PreH2 : (j < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < (n - 1 ))) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : (0 <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH22 : (((@Zlength Z) (times)) = m)) (PreH23 : (((@Zlength Z) (origins)) = m)) (PreH24 : (((@Zlength Z) (destinations)) = m)) (PreH25 : ((@Forall Z) (Z.le (0)) dist )) (PreH26 : ((@Forall Z) (Z.ge (100)) dist )) (PreH27 : ((@Forall Z) (Z.le (0)) times )) (PreH28 : ((@Forall Z) (Z.ge (100000)) times )) (PreH29 : ((@Forall Z) (Z.le (1)) origins )) (PreH30 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH31 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH32 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : (((@Zlength Z) (arrivals)) = n)) (PreH36 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH37 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH38 : ((@Forall Z) (Z.le (0)) latest )) (PreH39 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH40 : ((@Forall Z) (Z.le (0)) counts )) (PreH41 : ((@Forall Z) (Z.ge (m)) counts )) (PreH42 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH43 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cnt" ) )) # Int  |-> (cnt + (Znth j counts 0) ))
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solve_safety_wit_48 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth j arrivals 0) > (Znth j latest 0))) (PreH2 : (j < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < (n - 1 ))) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : (0 <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH22 : (((@Zlength Z) (times)) = m)) (PreH23 : (((@Zlength Z) (origins)) = m)) (PreH24 : (((@Zlength Z) (destinations)) = m)) (PreH25 : ((@Forall Z) (Z.le (0)) dist )) (PreH26 : ((@Forall Z) (Z.ge (100)) dist )) (PreH27 : ((@Forall Z) (Z.le (0)) times )) (PreH28 : ((@Forall Z) (Z.ge (100000)) times )) (PreH29 : ((@Forall Z) (Z.le (1)) origins )) (PreH30 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH31 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH32 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : (((@Zlength Z) (arrivals)) = n)) (PreH36 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH37 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH38 : ((@Forall Z) (Z.le (0)) latest )) (PreH39 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH40 : ((@Forall Z) (Z.le (0)) counts )) (PreH41 : ((@Forall Z) (Z.ge (m)) counts )) (PreH42 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH43 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cnt" ) )) # Int  |-> (cnt + (Znth j counts 0) ))
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_49 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "best" ) )) # Int  |-> cnt)
  **  ((( &( "pos" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_50 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "best" ) )) # Int  |-> cnt)
  **  ((( &( "pos" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_51 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_52 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_53 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth i current_dist 0) <= 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_54 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth i current_dist 0) <= 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_55 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= best)) (PreH8 : (best <= m)) (PreH9 : ((-1) <= pos)) (PreH10 : (pos < i)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (latest)) = n)) (PreH28 : (((@Zlength Z) (counts)) = n)) (PreH29 : (((@Zlength Z) (arrivals)) = n)) (PreH30 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH31 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH32 : ((@Forall Z) (Z.le (0)) latest )) (PreH33 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH34 : ((@Forall Z) (Z.le (0)) counts )) (PreH35 : ((@Forall Z) (Z.ge (m)) counts )) (PreH36 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH37 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH38 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH39 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_56 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (pos >= 0)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_57 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best <> 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth pos current_dist 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth pos current_dist 0) - 1 )) ”
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best <> 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth pos current_dist 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth pos current_dist 0) - 1 )) ”
).

Definition solve_safety_wit_57_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best <> 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth pos current_dist 0) - 1 ) <= INT_MAX) ”
.

Definition solve_safety_wit_57_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best <> 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((INT_MIN) <= ((Znth pos current_dist 0) - 1 )) ”
.

Definition solve_safety_wit_58 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best <> 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_59 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best <> 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) ((@replace_Znth Z) (pos) (((Znth pos current_dist 0) - 1 )) (current_dist)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + 1 )) ”
.

Definition solve_safety_wit_60 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best <> 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) ((@replace_Znth Z) (pos) (((Znth pos current_dist 0) - 1 )) (current_dist)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_61 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= pos)) (PreH6 : (pos < (n - 1 ))) (PreH7 : (0 < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1 ) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (old_arrivals)) = n)) (PreH29 : (((@Zlength Z) (new_arrivals)) = n)) (PreH30 : (((@Zlength Z) (latest)) = n)) (PreH31 : (((@Zlength Z) (counts)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (IntArray.full ( &( "arr" ) ) n new_arrivals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth i new_arrivals 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i new_arrivals 0) - 1 )) ”
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= pos)) (PreH6 : (pos < (n - 1 ))) (PreH7 : (0 < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1 ) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (old_arrivals)) = n)) (PreH29 : (((@Zlength Z) (new_arrivals)) = n)) (PreH30 : (((@Zlength Z) (latest)) = n)) (PreH31 : (((@Zlength Z) (counts)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (IntArray.full ( &( "arr" ) ) n new_arrivals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth i new_arrivals 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i new_arrivals 0) - 1 )) ”
).

Definition solve_safety_wit_61_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= pos)) (PreH6 : (pos < (n - 1 ))) (PreH7 : (0 < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1 ) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (old_arrivals)) = n)) (PreH29 : (((@Zlength Z) (new_arrivals)) = n)) (PreH30 : (((@Zlength Z) (latest)) = n)) (PreH31 : (((@Zlength Z) (counts)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (IntArray.full ( &( "arr" ) ) n new_arrivals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth i new_arrivals 0) - 1 ) <= INT_MAX) ”
.

Definition solve_safety_wit_61_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= pos)) (PreH6 : (pos < (n - 1 ))) (PreH7 : (0 < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1 ) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (old_arrivals)) = n)) (PreH29 : (((@Zlength Z) (new_arrivals)) = n)) (PreH30 : (((@Zlength Z) (latest)) = n)) (PreH31 : (((@Zlength Z) (counts)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (IntArray.full ( &( "arr" ) ) n new_arrivals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((INT_MIN) <= ((Znth i new_arrivals 0) - 1 )) ”
.

Definition solve_safety_wit_62 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= pos)) (PreH6 : (pos < (n - 1 ))) (PreH7 : (0 < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1 ) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (old_arrivals)) = n)) (PreH29 : (((@Zlength Z) (new_arrivals)) = n)) (PreH30 : (((@Zlength Z) (latest)) = n)) (PreH31 : (((@Zlength Z) (counts)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (IntArray.full ( &( "arr" ) ) n new_arrivals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_63 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) 0) >= (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= pos)) (PreH7 : (pos < (n - 1 ))) (PreH8 : (0 < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (old_arrivals)) = n)) (PreH30 : (((@Zlength Z) (new_arrivals)) = n)) (PreH31 : (((@Zlength Z) (latest)) = n)) (PreH32 : (((@Zlength Z) (counts)) = n)) (PreH33 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH34 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (m)) counts )) (PreH39 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH40 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full ( &( "arr" ) ) n ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_64 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) 0) >= (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= pos)) (PreH7 : (pos < (n - 1 ))) (PreH8 : (0 < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (old_arrivals)) = n)) (PreH30 : (((@Zlength Z) (new_arrivals)) = n)) (PreH31 : (((@Zlength Z) (latest)) = n)) (PreH32 : (((@Zlength Z) (counts)) = n)) (PreH33 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH34 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (m)) counts )) (PreH39 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH40 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full ( &( "arr" ) ) n ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_65 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= pos)) (PreH6 : (pos < (n - 1 ))) (PreH7 : (0 < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1 ) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (old_arrivals)) = n)) (PreH29 : (((@Zlength Z) (new_arrivals)) = n)) (PreH30 : (((@Zlength Z) (latest)) = n)) (PreH31 : (((@Zlength Z) (counts)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n new_arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((k_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k_2 - 1 )) ”
.

Definition solve_safety_wit_66 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= pos)) (PreH6 : (pos < (n - 1 ))) (PreH7 : (0 < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1 ) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (old_arrivals)) = n)) (PreH29 : (((@Zlength Z) (new_arrivals)) = n)) (PreH30 : (((@Zlength Z) (latest)) = n)) (PreH31 : (((@Zlength Z) (counts)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n new_arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_67 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) 0) < (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= pos)) (PreH7 : (pos < (n - 1 ))) (PreH8 : (0 < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (old_arrivals)) = n)) (PreH30 : (((@Zlength Z) (new_arrivals)) = n)) (PreH31 : (((@Zlength Z) (latest)) = n)) (PreH32 : (((@Zlength Z) (counts)) = n)) (PreH33 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH34 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (m)) counts )) (PreH39 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH40 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full ( &( "arr" ) ) n ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((k_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k_2 - 1 )) ”
.

Definition solve_safety_wit_68 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) 0) < (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= pos)) (PreH7 : (pos < (n - 1 ))) (PreH8 : (0 < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (old_arrivals)) = n)) (PreH30 : (((@Zlength Z) (new_arrivals)) = n)) (PreH31 : (((@Zlength Z) (latest)) = n)) (PreH32 : (((@Zlength Z) (counts)) = n)) (PreH33 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH34 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (m)) counts )) (PreH39 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH40 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full ( &( "arr" ) ) n ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_69 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z)  (PreH1 : (k_2 <= 0)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (times)) = m)) (PreH11 : (((@Zlength Z) (origins)) = m)) (PreH12 : (((@Zlength Z) (destinations)) = m)) (PreH13 : ((@Forall Z) (Z.le (0)) dist )) (PreH14 : ((@Forall Z) (Z.ge (100)) dist )) (PreH15 : ((@Forall Z) (Z.le (0)) times )) (PreH16 : ((@Forall Z) (Z.ge (100000)) times )) (PreH17 : ((@Forall Z) (Z.le (1)) origins )) (PreH18 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH19 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH20 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : (((@Zlength Z) (arrivals)) = n)) (PreH24 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH31 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_70 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (pos < 0)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_71 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best = 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_72 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z)  (PreH1 : (k_2 <= 0)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (times)) = m)) (PreH11 : (((@Zlength Z) (origins)) = m)) (PreH12 : (((@Zlength Z) (destinations)) = m)) (PreH13 : ((@Forall Z) (Z.le (0)) dist )) (PreH14 : ((@Forall Z) (Z.ge (100)) dist )) (PreH15 : ((@Forall Z) (Z.le (0)) times )) (PreH16 : ((@Forall Z) (Z.ge (100000)) times )) (PreH17 : ((@Forall Z) (Z.le (1)) origins )) (PreH18 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH19 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH20 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : (((@Zlength Z) (arrivals)) = n)) (PreH24 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH31 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_73 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (pos < 0)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_74 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best = 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_75 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full t m times )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full b m destinations )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) )) ”
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full t m times )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full b m destinations )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) )) ”
).

Definition solve_safety_wit_75_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full t m times )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full b m destinations )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) ) <= INT_MAX) ”
.

Definition solve_safety_wit_75_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full t m times )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full b m destinations )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((INT_MIN) <= ((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) )) ”
.

Definition solve_safety_wit_76 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full b m destinations )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) )) ”
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full b m destinations )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) )) ”
).

Definition solve_safety_wit_76_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full b m destinations )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) <= INT_MAX) ”
.

Definition solve_safety_wit_76_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full b m destinations )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((INT_MIN) <= (ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) )) ”
.

Definition solve_safety_wit_77 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full b m destinations )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (((Znth i destinations 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i destinations 0) - 1 )) ”
.

Definition solve_safety_wit_78 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full b m destinations )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_79 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full t m times )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full b m destinations )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "ans" ) )) # Int  |-> ((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) ))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_80 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full t m times )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full b m destinations )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "ans" ) )) # Int  |-> ((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) ))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_entail_wit_1 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z)  (PreH1 : (0 <= k)) (PreH2 : (k <= 100000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 10000)) (PreH7 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH8 : (((@Zlength Z) (times)) = m)) (PreH9 : (((@Zlength Z) (origins)) = m)) (PreH10 : (((@Zlength Z) (destinations)) = m)) (PreH11 : ((@Forall Z) (Z.le (0)) dist )) (PreH12 : ((@Forall Z) (Z.ge (100)) dist )) (PreH13 : ((@Forall Z) (Z.le (0)) times )) (PreH14 : ((@Forall Z) (Z.ge (100000)) times )) (PreH15 : ((@Forall Z) (Z.le (1)) origins )) (PreH16 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH17 : ((@Forall2 Z Z) Z.lt origins destinations )),
  (IntArray.undef_full ( &( "arr" ) ) 1000 )
  **  (IntArray.undef_full ( &( "off" ) ) 1000 )
  **  (IntArray.undef_full ( &( "late" ) ) 1000 )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
|--
  EX (latest_prefix: (@list Z))  (counts_prefix: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (latest_prefix)) = 0) ”
  &&  “ (((@Zlength Z) (counts_prefix)) = 0) ”
  &&  “ (WorkspacesZeroPrefix latest_prefix counts_prefix 0 ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.seg ( &( "late" ) ) 0 0 latest_prefix )
  **  (IntArray.undef_seg ( &( "late" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.seg ( &( "off" ) ) 0 0 counts_prefix )
  **  (IntArray.undef_seg ( &( "off" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z)  (PreH1 : (0 <= k)) (PreH2 : (k <= 100000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 10000)) (PreH7 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH8 : (((@Zlength Z) (times)) = m)) (PreH9 : (((@Zlength Z) (origins)) = m)) (PreH10 : (((@Zlength Z) (destinations)) = m)) (PreH11 : ((@Forall Z) (Z.le (0)) dist )) (PreH12 : ((@Forall Z) (Z.ge (100)) dist )) (PreH13 : ((@Forall Z) (Z.le (0)) times )) (PreH14 : ((@Forall Z) (Z.ge (100000)) times )) (PreH15 : ((@Forall Z) (Z.le (1)) origins )) (PreH16 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH17 : ((@Forall2 Z Z) Z.lt origins destinations )),
  (IntArray.undef_full ( &( "arr" ) ) 1000 )
  **  (IntArray.undef_full ( &( "off" ) ) 1000 )
  **  (IntArray.undef_full ( &( "late" ) ) 1000 )
|--
  “ (WorkspacesZeroPrefix (@nil Z) (@nil Z) 0 ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  (IntArray.undef_seg ( &( "late" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
).

Definition solve_entail_wit_1_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z)  (PreH1 : (0 <= k)) (PreH2 : (k <= 100000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 10000)) (PreH7 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH8 : (((@Zlength Z) (times)) = m)) (PreH9 : (((@Zlength Z) (origins)) = m)) (PreH10 : (((@Zlength Z) (destinations)) = m)) (PreH11 : ((@Forall Z) (Z.le (0)) dist )) (PreH12 : ((@Forall Z) (Z.ge (100)) dist )) (PreH13 : ((@Forall Z) (Z.le (0)) times )) (PreH14 : ((@Forall Z) (Z.ge (100000)) times )) (PreH15 : ((@Forall Z) (Z.le (1)) origins )) (PreH16 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH17 : ((@Forall2 Z Z) Z.lt origins destinations )),
  (IntArray.undef_full ( &( "arr" ) ) 1000 )
  **  (IntArray.undef_full ( &( "off" ) ) 1000 )
  **  (IntArray.undef_full ( &( "late" ) ) 1000 )
|--
  “ (WorkspacesZeroPrefix (@nil Z) (@nil Z) 0 ) ”
.

Definition solve_entail_wit_1_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z)  (PreH1 : (0 <= k)) (PreH2 : (k <= 100000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 10000)) (PreH7 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH8 : (((@Zlength Z) (times)) = m)) (PreH9 : (((@Zlength Z) (origins)) = m)) (PreH10 : (((@Zlength Z) (destinations)) = m)) (PreH11 : ((@Forall Z) (Z.le (0)) dist )) (PreH12 : ((@Forall Z) (Z.ge (100)) dist )) (PreH13 : ((@Forall Z) (Z.le (0)) times )) (PreH14 : ((@Forall Z) (Z.ge (100000)) times )) (PreH15 : ((@Forall Z) (Z.le (1)) origins )) (PreH16 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH17 : ((@Forall2 Z Z) Z.lt origins destinations )),
  (IntArray.undef_full ( &( "arr" ) ) 1000 )
  **  (IntArray.undef_full ( &( "off" ) ) 1000 )
  **  (IntArray.undef_full ( &( "late" ) ) 1000 )
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
.

Definition solve_entail_wit_1_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z)  (PreH1 : (0 <= k)) (PreH2 : (k <= 100000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 10000)) (PreH7 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH8 : (((@Zlength Z) (times)) = m)) (PreH9 : (((@Zlength Z) (origins)) = m)) (PreH10 : (((@Zlength Z) (destinations)) = m)) (PreH11 : ((@Forall Z) (Z.le (0)) dist )) (PreH12 : ((@Forall Z) (Z.ge (100)) dist )) (PreH13 : ((@Forall Z) (Z.le (0)) times )) (PreH14 : ((@Forall Z) (Z.ge (100000)) times )) (PreH15 : ((@Forall Z) (Z.le (1)) origins )) (PreH16 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH17 : ((@Forall2 Z Z) Z.lt origins destinations )),
  (IntArray.undef_full ( &( "arr" ) ) 1000 )
  **  (IntArray.undef_full ( &( "off" ) ) 1000 )
  **  (IntArray.undef_full ( &( "late" ) ) 1000 )
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
.

Definition solve_entail_wit_1_split_goal_spatial :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z)  (PreH1 : (0 <= k)) (PreH2 : (k <= 100000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 10000)) (PreH7 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH8 : (((@Zlength Z) (times)) = m)) (PreH9 : (((@Zlength Z) (origins)) = m)) (PreH10 : (((@Zlength Z) (destinations)) = m)) (PreH11 : ((@Forall Z) (Z.le (0)) dist )) (PreH12 : ((@Forall Z) (Z.ge (100)) dist )) (PreH13 : ((@Forall Z) (Z.le (0)) times )) (PreH14 : ((@Forall Z) (Z.ge (100000)) times )) (PreH15 : ((@Forall Z) (Z.le (1)) origins )) (PreH16 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH17 : ((@Forall2 Z Z) Z.lt origins destinations )),
  (IntArray.undef_full ( &( "arr" ) ) 1000 )
  **  (IntArray.undef_full ( &( "off" ) ) 1000 )
  **  (IntArray.undef_full ( &( "late" ) ) 1000 )
|--
  (IntArray.undef_seg ( &( "late" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_entail_wit_2 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  (IntArray.seg ( &( "off" ) ) 0 (i + 1 ) ((@app Z) (counts_prefix) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "off" ) ) (i + 1 ) n )
  **  (IntArray.seg ( &( "late" ) ) 0 (i + 1 ) ((@app Z) (latest_prefix) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "late" ) ) (i + 1 ) n )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (latest_prefix_2: (@list Z))  (counts_prefix_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (latest_prefix_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (counts_prefix_2)) = (i + 1 )) ”
  &&  “ (WorkspacesZeroPrefix latest_prefix_2 counts_prefix_2 (i + 1 ) ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.seg ( &( "late" ) ) 0 (i + 1 ) latest_prefix_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) (i + 1 ) n )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.seg ( &( "off" ) ) 0 (i + 1 ) counts_prefix_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) (i + 1 ) n )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  TT && emp 
|--
  “ (WorkspacesZeroPrefix ((@app Z) (latest_prefix) (((@cons Z) (0) ((@nil Z))))) ((@app Z) (counts_prefix) (((@cons Z) (0) ((@nil Z))))) (i + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (counts_prefix) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (latest_prefix) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition solve_entail_wit_2_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  (WorkspacesZeroPrefix ((@app Z) (latest_prefix) (((@cons Z) (0) ((@nil Z))))) ((@app Z) (counts_prefix) (((@cons Z) (0) ((@nil Z))))) (i + 1 ) )
.

Definition solve_entail_wit_2_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  (((@Zlength Z) (((@app Z) (counts_prefix) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 ))
.

Definition solve_entail_wit_2_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  (((@Zlength Z) (((@app Z) (latest_prefix) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 ))
.

Definition solve_entail_wit_3 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.seg ( &( "late" ) ) 0 i latest_prefix )
  **  (IntArray.undef_seg ( &( "late" ) ) i n )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.seg ( &( "off" ) ) 0 i counts_prefix )
  **  (IntArray.undef_seg ( &( "off" ) ) i n )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (latest: (@list Z))  (counts: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) counts ) ”
  &&  “ (PassengerAggregationPrefix n m times origins destinations 0 latest counts ) ”
  &&  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  TT && emp 
|--
  “ (PassengerAggregationPrefix n m times origins destinations 0 latest_prefix counts_prefix ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) counts_prefix ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_prefix ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_prefix ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_prefix ) ”
  &&  emp
).

Definition solve_entail_wit_3_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  (PassengerAggregationPrefix n m times origins destinations 0 latest_prefix counts_prefix )
.

Definition solve_entail_wit_3_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  ((@Forall Z) (Z.ge (0)) counts_prefix )
.

Definition solve_entail_wit_3_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  ((@Forall Z) (Z.le (0)) counts_prefix )
.

Definition solve_entail_wit_3_split_goal_4 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  ((@Forall Z) (Z.ge (100000)) latest_prefix )
.

Definition solve_entail_wit_3_split_goal_5 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  ((@Forall Z) (Z.le (0)) latest_prefix )
.

Definition solve_entail_wit_4 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full b m destinations )
  **  ((( &( "y" ) )) # Int  |-> ((Znth i destinations 0) - 1 ))
  **  (IntArray.full a m origins )
  **  ((( &( "x" ) )) # Int  |-> ((Znth i origins 0) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= (((@Znth Z) (i) (origins) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (origins) (0)) - 1 ) < n) ”
  &&  “ ((((@Znth Z) (i) (origins) (0)) - 1 ) = (((@Znth Z) (i) (origins) (0)) - 1 )) ”
  &&  “ (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n) ”
  &&  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) = (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (m >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) counts ) ”
  &&  “ (PassengerAggregationPrefix n m times origins destinations i latest counts ) ”
  &&  ((( &( "x" ) )) # Int  |-> (((@Znth Z) (i) (origins) (0)) - 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> (((@Znth Z) (i) (destinations) (0)) - 1 ))
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i origins 0) - 1 ) <= INT_MAX)) (PreH6 : (((Znth i destinations 0) - 1 ) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((Znth i origins 0) - 1 ) >= INT_MIN)) (PreH12 : (((Znth i destinations 0) - 1 ) >= INT_MIN)) (PreH13 : (i < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (0 <= k)) (PreH32 : (k <= 100000)) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (i)) counts )) (PreH39 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  TT && emp 
|--
  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n) ”
  &&  “ (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (origins) (0)) - 1 ) < n) ”
  &&  “ (0 <= (((@Znth Z) (i) (origins) (0)) - 1 )) ”
  &&  emp
).

Definition solve_entail_wit_4_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i origins 0) - 1 ) <= INT_MAX)) (PreH6 : (((Znth i destinations 0) - 1 ) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((Znth i origins 0) - 1 ) >= INT_MIN)) (PreH12 : (((Znth i destinations 0) - 1 ) >= INT_MIN)) (PreH13 : (i < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (0 <= k)) (PreH32 : (k <= 100000)) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (i)) counts )) (PreH39 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)
.

Definition solve_entail_wit_4_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i origins 0) - 1 ) <= INT_MAX)) (PreH6 : (((Znth i destinations 0) - 1 ) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((Znth i origins 0) - 1 ) >= INT_MIN)) (PreH12 : (((Znth i destinations 0) - 1 ) >= INT_MIN)) (PreH13 : (i < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (0 <= k)) (PreH32 : (k <= 100000)) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (i)) counts )) (PreH39 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))
.

Definition solve_entail_wit_4_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i origins 0) - 1 ) <= INT_MAX)) (PreH6 : (((Znth i destinations 0) - 1 ) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((Znth i origins 0) - 1 ) >= INT_MIN)) (PreH12 : (((Znth i destinations 0) - 1 ) >= INT_MIN)) (PreH13 : (i < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (0 <= k)) (PreH32 : (k <= 100000)) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (i)) counts )) (PreH39 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)
.

Definition solve_entail_wit_4_split_goal_4 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i origins 0) - 1 ) <= INT_MAX)) (PreH6 : (((Znth i destinations 0) - 1 ) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((Znth i origins 0) - 1 ) >= INT_MIN)) (PreH12 : (((Znth i destinations 0) - 1 ) >= INT_MIN)) (PreH13 : (i < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (0 <= k)) (PreH32 : (k <= 100000)) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (i)) counts )) (PreH39 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))
.

Definition solve_entail_wit_5_1 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full ( &( "late" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) )
  **  (IntArray.full t m times )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (latest_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (((@Zlength Z) (latest_2)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) counts_2 ) ”
  &&  “ (PassengerAggregationPrefix n m times origins destinations (i + 1 ) latest_2 counts_2 ) ”
  &&  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  TT && emp 
|--
  “ (PassengerAggregationPrefix n m times origins destinations (i + 1 ) ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)))) = n) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)))) = n) ”
  &&  emp
).

Definition solve_entail_wit_5_1_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (PassengerAggregationPrefix n m times origins destinations (i + 1 ) ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) )
.

Definition solve_entail_wit_5_1_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  ((@Forall Z) (Z.ge ((i + 1 ))) ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) )
.

Definition solve_entail_wit_5_1_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) )
.

Definition solve_entail_wit_5_1_split_goal_4 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  ((@Forall Z) (Z.ge (100000)) ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) )
.

Definition solve_entail_wit_5_1_split_goal_5 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) )
.

Definition solve_entail_wit_5_1_split_goal_6 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (((@Zlength Z) (((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)))) = n)
.

Definition solve_entail_wit_5_1_split_goal_7 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (((@Zlength Z) (((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)))) = n)
.

Definition solve_entail_wit_5_2 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (latest_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (((@Zlength Z) (latest_2)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) counts_2 ) ”
  &&  “ (PassengerAggregationPrefix n m times origins destinations (i + 1 ) latest_2 counts_2 ) ”
  &&  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  TT && emp 
|--
  “ (PassengerAggregationPrefix n m times origins destinations (i + 1 ) latest ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) ) ”
  &&  “ ((@Forall Z) (Z.ge ((i + 1 ))) ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)))) = n) ”
  &&  emp
).

Definition solve_entail_wit_5_2_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (PassengerAggregationPrefix n m times origins destinations (i + 1 ) latest ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) )
.

Definition solve_entail_wit_5_2_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  ((@Forall Z) (Z.ge ((i + 1 ))) ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) )
.

Definition solve_entail_wit_5_2_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)) )
.

Definition solve_entail_wit_5_2_split_goal_4 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (((@Zlength Z) (((@replace_Znth Z) ((((@Znth Z) (i) (destinations) (0)) - 1 )) (((Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0) + 1 )) (counts)))) = n)
.

Definition solve_entail_wit_6 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_prefix: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 200000) ”
  &&  “ (((@Zlength Z) (arrivals_prefix)) = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (StationSummaryState n m times origins destinations latest_2 counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ (ArrivalSimulationPrefix n dist latest_2 arrivals_prefix 0 0 ) ”
  &&  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.seg ( &( "arr" ) ) 0 0 arrivals_prefix )
  **  (IntArray.undef_seg ( &( "arr" ) ) 0 n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  TT && emp 
|--
  “ (ArrivalSimulationPrefix n dist latest (@nil Z) 0 0 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ (StationSummaryState n m times origins destinations latest counts ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition solve_entail_wit_6_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (ArrivalSimulationPrefix n dist latest (@nil Z) 0 0 )
.

Definition solve_entail_wit_6_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  ((@Forall Z) (Z.ge (m)) counts )
.

Definition solve_entail_wit_6_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (StationSummaryState n m times origins destinations latest counts )
.

Definition solve_entail_wit_6_split_goal_4 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solve_entail_wit_7_1 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_prefix_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= ((Znth i latest 0) + (Znth i dist 0) )) ”
  &&  “ (((Znth i latest 0) + (Znth i dist 0) ) <= 200000) ”
  &&  “ (((@Zlength Z) (arrivals_prefix_2)) = (i + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (StationSummaryState n m times origins destinations latest_2 counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ (ArrivalSimulationPrefix n dist latest_2 arrivals_prefix_2 (i + 1 ) ((Znth i latest 0) + (Znth i dist 0) ) ) ”
  &&  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) arrivals_prefix_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  TT && emp 
|--
  “ (ArrivalSimulationPrefix n dist latest ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) (i + 1 ) ((Znth i latest 0) + (Znth i dist 0) ) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ (((Znth i latest 0) + (Znth i dist 0) ) <= 200000) ”
  &&  “ (0 <= ((Znth i latest 0) + (Znth i dist 0) )) ”
  &&  emp
).

Definition solve_entail_wit_7_1_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (ArrivalSimulationPrefix n dist latest ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) (i + 1 ) ((Znth i latest 0) + (Znth i dist 0) ) )
.

Definition solve_entail_wit_7_1_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (((@Zlength Z) (((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))))) = (i + 1 ))
.

Definition solve_entail_wit_7_1_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (((Znth i latest 0) + (Znth i dist 0) ) <= 200000)
.

Definition solve_entail_wit_7_1_split_goal_4 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (0 <= ((Znth i latest 0) + (Znth i dist 0) ))
.

Definition solve_entail_wit_7_2 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_prefix_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (cur + (Znth i dist 0) )) ”
  &&  “ ((cur + (Znth i dist 0) ) <= 200000) ”
  &&  “ (((@Zlength Z) (arrivals_prefix_2)) = (i + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (StationSummaryState n m times origins destinations latest_2 counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ (ArrivalSimulationPrefix n dist latest_2 arrivals_prefix_2 (i + 1 ) (cur + (Znth i dist 0) ) ) ”
  &&  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) arrivals_prefix_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  TT && emp 
|--
  “ (ArrivalSimulationPrefix n dist latest ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) (i + 1 ) (cur + (Znth i dist 0) ) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ ((cur + (Znth i dist 0) ) <= 200000) ”
  &&  “ (0 <= (cur + (Znth i dist 0) )) ”
  &&  emp
).

Definition solve_entail_wit_7_2_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (ArrivalSimulationPrefix n dist latest ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) (i + 1 ) (cur + (Znth i dist 0) ) )
.

Definition solve_entail_wit_7_2_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (((@Zlength Z) (((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))))) = (i + 1 ))
.

Definition solve_entail_wit_7_2_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  ((cur + (Znth i dist 0) ) <= 200000)
.

Definition solve_entail_wit_7_2_split_goal_4 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (0 <= (cur + (Znth i dist 0) ))
.

Definition solve_entail_wit_7_3 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_prefix_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (Znth i latest 0)) ”
  &&  “ ((Znth i latest 0) <= 200000) ”
  &&  “ (((@Zlength Z) (arrivals_prefix_2)) = (i + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (StationSummaryState n m times origins destinations latest_2 counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ (ArrivalSimulationPrefix n dist latest_2 arrivals_prefix_2 (i + 1 ) (Znth i latest 0) ) ”
  &&  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) arrivals_prefix_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  TT && emp 
|--
  “ (ArrivalSimulationPrefix n dist latest ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) (i + 1 ) (Znth i latest 0) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ ((Znth i latest 0) <= 200000) ”
  &&  emp
).

Definition solve_entail_wit_7_3_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (ArrivalSimulationPrefix n dist latest ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) (i + 1 ) (Znth i latest 0) )
.

Definition solve_entail_wit_7_3_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (((@Zlength Z) (((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))))) = (i + 1 ))
.

Definition solve_entail_wit_7_3_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  ((Znth i latest 0) <= 200000)
.

Definition solve_entail_wit_7_4 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_prefix_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= cur) ”
  &&  “ (cur <= 200000) ”
  &&  “ (((@Zlength Z) (arrivals_prefix_2)) = (i + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (StationSummaryState n m times origins destinations latest_2 counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ (ArrivalSimulationPrefix n dist latest_2 arrivals_prefix_2 (i + 1 ) cur ) ”
  &&  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) arrivals_prefix_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  TT && emp 
|--
  “ (ArrivalSimulationPrefix n dist latest ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) (i + 1 ) cur ) ”
  &&  “ (((@Zlength Z) (((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition solve_entail_wit_7_4_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (ArrivalSimulationPrefix n dist latest ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) (i + 1 ) cur )
.

Definition solve_entail_wit_7_4_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (((@Zlength Z) (((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))))) = (i + 1 ))
.

Definition solve_entail_wit_8 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts )) (PreH25 : ((@Forall Z) (Z.le (0)) latest )) (PreH26 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH27 : ((@Forall Z) (Z.le (0)) counts )) (PreH28 : ((@Forall Z) (Z.ge (m)) counts )) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.seg ( &( "arr" ) ) 0 i arrivals_prefix )
  **  (IntArray.undef_seg ( &( "arr" ) ) i n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (current_dist: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals: (@list Z)) ,
  “ (0 <= k) ”
  &&  “ (k <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (current_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (latest_2)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = n) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals ) ”
  &&  “ (BoosterProgress n m k k dist times origins destinations current_dist latest_2 counts_2 arrivals ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts )) (PreH25 : ((@Forall Z) (Z.le (0)) latest )) (PreH26 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH27 : ((@Forall Z) (Z.le (0)) counts )) (PreH28 : ((@Forall Z) (Z.ge (m)) counts )) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  TT && emp 
|--
  “ (BoosterProgress n m k k dist times origins destinations dist latest counts arrivals_prefix ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals_prefix ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals_prefix ) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  emp
).

Definition solve_entail_wit_8_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts )) (PreH25 : ((@Forall Z) (Z.le (0)) latest )) (PreH26 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH27 : ((@Forall Z) (Z.le (0)) counts )) (PreH28 : ((@Forall Z) (Z.ge (m)) counts )) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (BoosterProgress n m k k dist times origins destinations dist latest counts arrivals_prefix )
.

Definition solve_entail_wit_8_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts )) (PreH25 : ((@Forall Z) (Z.le (0)) latest )) (PreH26 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH27 : ((@Forall Z) (Z.le (0)) counts )) (PreH28 : ((@Forall Z) (Z.ge (m)) counts )) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  ((@Forall Z) (Z.ge (200000)) arrivals_prefix )
.

Definition solve_entail_wit_8_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts )) (PreH25 : ((@Forall Z) (Z.le (0)) latest )) (PreH26 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH27 : ((@Forall Z) (Z.le (0)) counts )) (PreH28 : ((@Forall Z) (Z.ge (m)) counts )) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  ((@Forall Z) (Z.le (0)) arrivals_prefix )
.

Definition solve_entail_wit_8_split_goal_4 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts )) (PreH25 : ((@Forall Z) (Z.le (0)) latest )) (PreH26 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH27 : ((@Forall Z) (Z.le (0)) counts )) (PreH28 : ((@Forall Z) (Z.ge (m)) counts )) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (((@Zlength Z) (counts)) = n)
.

Definition solve_entail_wit_8_split_goal_5 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts )) (PreH25 : ((@Forall Z) (Z.le (0)) latest )) (PreH26 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH27 : ((@Forall Z) (Z.le (0)) counts )) (PreH28 : ((@Forall Z) (Z.ge (m)) counts )) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (((@Zlength Z) (latest)) = n)
.

Definition solve_entail_wit_9 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z)  (PreH1 : (k_2 > 0)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (times)) = m)) (PreH11 : (((@Zlength Z) (origins)) = m)) (PreH12 : (((@Zlength Z) (destinations)) = m)) (PreH13 : ((@Forall Z) (Z.le (0)) dist )) (PreH14 : ((@Forall Z) (Z.ge (100)) dist )) (PreH15 : ((@Forall Z) (Z.le (0)) times )) (PreH16 : ((@Forall Z) (Z.ge (100000)) times )) (PreH17 : ((@Forall Z) (Z.le (1)) origins )) (PreH18 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH19 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH20 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : (((@Zlength Z) (arrivals)) = n)) (PreH24 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH31 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )),
  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (current_dist_2: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_2: (@list Z)) ,
  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (current_dist_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (latest_2)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = n) ”
  &&  “ (((@Zlength Z) (arrivals_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals_2 ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2 ) ”
  &&  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 0 0 (-1) ) ”
  &&  (IntArray.full d (n - 1 ) current_dist_2 )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z)  (PreH1 : (k_2 > 0)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (times)) = m)) (PreH11 : (((@Zlength Z) (origins)) = m)) (PreH12 : (((@Zlength Z) (destinations)) = m)) (PreH13 : ((@Forall Z) (Z.le (0)) dist )) (PreH14 : ((@Forall Z) (Z.ge (100)) dist )) (PreH15 : ((@Forall Z) (Z.le (0)) times )) (PreH16 : ((@Forall Z) (Z.ge (100000)) times )) (PreH17 : ((@Forall Z) (Z.le (1)) origins )) (PreH18 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH19 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH20 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : (((@Zlength Z) (arrivals)) = n)) (PreH24 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH31 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )),
  TT && emp 
|--
  “ (EdgeChoicePrefix n current_dist counts latest arrivals 0 0 (-1) ) ”
  &&  emp
).

Definition solve_entail_wit_9_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z)  (PreH1 : (k_2 > 0)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (times)) = m)) (PreH11 : (((@Zlength Z) (origins)) = m)) (PreH12 : (((@Zlength Z) (destinations)) = m)) (PreH13 : ((@Forall Z) (Z.le (0)) dist )) (PreH14 : ((@Forall Z) (Z.ge (100)) dist )) (PreH15 : ((@Forall Z) (Z.le (0)) times )) (PreH16 : ((@Forall Z) (Z.ge (100000)) times )) (PreH17 : ((@Forall Z) (Z.le (1)) origins )) (PreH18 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH19 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH20 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : (((@Zlength Z) (arrivals)) = n)) (PreH24 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH31 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )),
  (EdgeChoicePrefix n current_dist counts latest arrivals 0 0 (-1) )
.

Definition solve_entail_wit_10 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth i current_dist 0) > 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (current_dist_2: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_2: (@list Z)) ,
  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ ((i + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= m) ”
  &&  “ ((-1) <= pos) ”
  &&  “ (pos < i) ”
  &&  “ (0 < ((@Znth Z) (i) (current_dist_2) (0))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (current_dist_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (latest_2)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = n) ”
  &&  “ (((@Zlength Z) (arrivals_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals_2 ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2 ) ”
  &&  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 i best pos ) ”
  &&  “ (MarginalBenefitScan counts_2 latest_2 arrivals_2 i (i + 1 ) 0 ) ”
  &&  (IntArray.full d (n - 1 ) current_dist_2 )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth i current_dist 0) > 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  TT && emp 
|--
  “ (MarginalBenefitScan counts latest arrivals i (i + 1 ) 0 ) ”
  &&  emp
).

Definition solve_entail_wit_10_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth i current_dist 0) > 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (MarginalBenefitScan counts latest arrivals i (i + 1 ) 0 )
.

Definition solve_entail_wit_11 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth j arrivals 0) > (Znth j latest 0))) (PreH2 : (j < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < (n - 1 ))) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : (0 <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH22 : (((@Zlength Z) (times)) = m)) (PreH23 : (((@Zlength Z) (origins)) = m)) (PreH24 : (((@Zlength Z) (destinations)) = m)) (PreH25 : ((@Forall Z) (Z.le (0)) dist )) (PreH26 : ((@Forall Z) (Z.ge (100)) dist )) (PreH27 : ((@Forall Z) (Z.le (0)) times )) (PreH28 : ((@Forall Z) (Z.ge (100000)) times )) (PreH29 : ((@Forall Z) (Z.le (1)) origins )) (PreH30 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH31 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH32 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : (((@Zlength Z) (arrivals)) = n)) (PreH36 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH37 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH38 : ((@Forall Z) (Z.le (0)) latest )) (PreH39 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH40 : ((@Forall Z) (Z.le (0)) counts )) (PreH41 : ((@Forall Z) (Z.ge (m)) counts )) (PreH42 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH43 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (current_dist_2: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_2: (@list Z)) ,
  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= (cnt + (Znth j counts 0) )) ”
  &&  “ ((cnt + (Znth j counts 0) ) <= m) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= m) ”
  &&  “ ((-1) <= pos) ”
  &&  “ (pos < i) ”
  &&  “ (0 < ((@Znth Z) (i) (current_dist_2) (0))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (current_dist_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (latest_2)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = n) ”
  &&  “ (((@Zlength Z) (arrivals_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals_2 ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2 ) ”
  &&  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 i best pos ) ”
  &&  “ (MarginalBenefitScan counts_2 latest_2 arrivals_2 i (j + 1 ) (cnt + (Znth j counts 0) ) ) ”
  &&  (IntArray.full d (n - 1 ) current_dist_2 )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth j arrivals 0) > (Znth j latest 0))) (PreH2 : (j < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < (n - 1 ))) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : (0 <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH22 : (((@Zlength Z) (times)) = m)) (PreH23 : (((@Zlength Z) (origins)) = m)) (PreH24 : (((@Zlength Z) (destinations)) = m)) (PreH25 : ((@Forall Z) (Z.le (0)) dist )) (PreH26 : ((@Forall Z) (Z.ge (100)) dist )) (PreH27 : ((@Forall Z) (Z.le (0)) times )) (PreH28 : ((@Forall Z) (Z.ge (100000)) times )) (PreH29 : ((@Forall Z) (Z.le (1)) origins )) (PreH30 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH31 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH32 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : (((@Zlength Z) (arrivals)) = n)) (PreH36 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH37 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH38 : ((@Forall Z) (Z.le (0)) latest )) (PreH39 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH40 : ((@Forall Z) (Z.le (0)) counts )) (PreH41 : ((@Forall Z) (Z.ge (m)) counts )) (PreH42 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH43 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  TT && emp 
|--
  “ (MarginalBenefitScan counts latest arrivals i (j + 1 ) (cnt + (Znth j counts 0) ) ) ”
  &&  “ ((cnt + (Znth j counts 0) ) <= m) ”
  &&  “ (0 <= (cnt + (Znth j counts 0) )) ”
  &&  emp
).

Definition solve_entail_wit_11_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth j arrivals 0) > (Znth j latest 0))) (PreH2 : (j < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < (n - 1 ))) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : (0 <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH22 : (((@Zlength Z) (times)) = m)) (PreH23 : (((@Zlength Z) (origins)) = m)) (PreH24 : (((@Zlength Z) (destinations)) = m)) (PreH25 : ((@Forall Z) (Z.le (0)) dist )) (PreH26 : ((@Forall Z) (Z.ge (100)) dist )) (PreH27 : ((@Forall Z) (Z.le (0)) times )) (PreH28 : ((@Forall Z) (Z.ge (100000)) times )) (PreH29 : ((@Forall Z) (Z.le (1)) origins )) (PreH30 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH31 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH32 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : (((@Zlength Z) (arrivals)) = n)) (PreH36 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH37 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH38 : ((@Forall Z) (Z.le (0)) latest )) (PreH39 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH40 : ((@Forall Z) (Z.le (0)) counts )) (PreH41 : ((@Forall Z) (Z.ge (m)) counts )) (PreH42 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH43 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (MarginalBenefitScan counts latest arrivals i (j + 1 ) (cnt + (Znth j counts 0) ) )
.

Definition solve_entail_wit_11_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth j arrivals 0) > (Znth j latest 0))) (PreH2 : (j < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < (n - 1 ))) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : (0 <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH22 : (((@Zlength Z) (times)) = m)) (PreH23 : (((@Zlength Z) (origins)) = m)) (PreH24 : (((@Zlength Z) (destinations)) = m)) (PreH25 : ((@Forall Z) (Z.le (0)) dist )) (PreH26 : ((@Forall Z) (Z.ge (100)) dist )) (PreH27 : ((@Forall Z) (Z.le (0)) times )) (PreH28 : ((@Forall Z) (Z.ge (100000)) times )) (PreH29 : ((@Forall Z) (Z.le (1)) origins )) (PreH30 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH31 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH32 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : (((@Zlength Z) (arrivals)) = n)) (PreH36 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH37 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH38 : ((@Forall Z) (Z.le (0)) latest )) (PreH39 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH40 : ((@Forall Z) (Z.le (0)) counts )) (PreH41 : ((@Forall Z) (Z.ge (m)) counts )) (PreH42 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH43 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  ((cnt + (Znth j counts 0) ) <= m)
.

Definition solve_entail_wit_11_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth j arrivals 0) > (Znth j latest 0))) (PreH2 : (j < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < (n - 1 ))) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : (0 <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH22 : (((@Zlength Z) (times)) = m)) (PreH23 : (((@Zlength Z) (origins)) = m)) (PreH24 : (((@Zlength Z) (destinations)) = m)) (PreH25 : ((@Forall Z) (Z.le (0)) dist )) (PreH26 : ((@Forall Z) (Z.ge (100)) dist )) (PreH27 : ((@Forall Z) (Z.le (0)) times )) (PreH28 : ((@Forall Z) (Z.ge (100000)) times )) (PreH29 : ((@Forall Z) (Z.le (1)) origins )) (PreH30 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH31 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH32 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : (((@Zlength Z) (arrivals)) = n)) (PreH36 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH37 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH38 : ((@Forall Z) (Z.le (0)) latest )) (PreH39 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH40 : ((@Forall Z) (Z.le (0)) counts )) (PreH41 : ((@Forall Z) (Z.ge (m)) counts )) (PreH42 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH43 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (0 <= (cnt + (Znth j counts 0) ))
.

Definition solve_entail_wit_12_1 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : (j >= n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : (0 <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : (((@Zlength Z) (arrivals)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH36 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH37 : ((@Forall Z) (Z.le (0)) latest )) (PreH38 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH39 : ((@Forall Z) (Z.le (0)) counts )) (PreH40 : ((@Forall Z) (Z.ge (m)) counts )) (PreH41 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH42 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (current_dist_2: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_2: (@list Z)) ,
  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= m) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= m) ”
  &&  “ ((-1) <= pos) ”
  &&  “ (pos < i) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 < ((@Znth Z) (i) (current_dist_2) (0))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2 ) ”
  &&  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 i best pos ) ”
  &&  “ (EdgeMarginalBenefit n counts_2 latest_2 arrivals_2 i cnt ) ”
  &&  (IntArray.full d (n - 1 ) current_dist_2 )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : (j >= n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : (0 <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : (((@Zlength Z) (arrivals)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH36 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH37 : ((@Forall Z) (Z.le (0)) latest )) (PreH38 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH39 : ((@Forall Z) (Z.le (0)) counts )) (PreH40 : ((@Forall Z) (Z.ge (m)) counts )) (PreH41 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH42 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  TT && emp 
|--
  “ (EdgeMarginalBenefit n counts latest arrivals i cnt ) ”
  &&  emp
).

Definition solve_entail_wit_12_1_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : (j >= n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : (0 <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : (((@Zlength Z) (arrivals)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH36 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH37 : ((@Forall Z) (Z.le (0)) latest )) (PreH38 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH39 : ((@Forall Z) (Z.le (0)) counts )) (PreH40 : ((@Forall Z) (Z.ge (m)) counts )) (PreH41 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH42 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (EdgeMarginalBenefit n counts latest arrivals i cnt )
.

Definition solve_entail_wit_12_2 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth j arrivals 0) <= (Znth j latest 0))) (PreH2 : (j < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < (n - 1 ))) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : (0 <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH22 : (((@Zlength Z) (times)) = m)) (PreH23 : (((@Zlength Z) (origins)) = m)) (PreH24 : (((@Zlength Z) (destinations)) = m)) (PreH25 : ((@Forall Z) (Z.le (0)) dist )) (PreH26 : ((@Forall Z) (Z.ge (100)) dist )) (PreH27 : ((@Forall Z) (Z.le (0)) times )) (PreH28 : ((@Forall Z) (Z.ge (100000)) times )) (PreH29 : ((@Forall Z) (Z.le (1)) origins )) (PreH30 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH31 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH32 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : (((@Zlength Z) (arrivals)) = n)) (PreH36 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH37 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH38 : ((@Forall Z) (Z.le (0)) latest )) (PreH39 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH40 : ((@Forall Z) (Z.le (0)) counts )) (PreH41 : ((@Forall Z) (Z.ge (m)) counts )) (PreH42 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH43 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (current_dist_2: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_2: (@list Z)) ,
  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (0 <= (cnt + (Znth j counts 0) )) ”
  &&  “ ((cnt + (Znth j counts 0) ) <= m) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= m) ”
  &&  “ ((-1) <= pos) ”
  &&  “ (pos < i) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 < ((@Znth Z) (i) (current_dist_2) (0))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2 ) ”
  &&  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 i best pos ) ”
  &&  “ (EdgeMarginalBenefit n counts_2 latest_2 arrivals_2 i (cnt + (Znth j counts 0) ) ) ”
  &&  (IntArray.full d (n - 1 ) current_dist_2 )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth j arrivals 0) <= (Znth j latest 0))) (PreH2 : (j < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < (n - 1 ))) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : (0 <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH22 : (((@Zlength Z) (times)) = m)) (PreH23 : (((@Zlength Z) (origins)) = m)) (PreH24 : (((@Zlength Z) (destinations)) = m)) (PreH25 : ((@Forall Z) (Z.le (0)) dist )) (PreH26 : ((@Forall Z) (Z.ge (100)) dist )) (PreH27 : ((@Forall Z) (Z.le (0)) times )) (PreH28 : ((@Forall Z) (Z.ge (100000)) times )) (PreH29 : ((@Forall Z) (Z.le (1)) origins )) (PreH30 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH31 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH32 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : (((@Zlength Z) (arrivals)) = n)) (PreH36 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH37 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH38 : ((@Forall Z) (Z.le (0)) latest )) (PreH39 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH40 : ((@Forall Z) (Z.le (0)) counts )) (PreH41 : ((@Forall Z) (Z.ge (m)) counts )) (PreH42 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH43 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  TT && emp 
|--
  “ (EdgeMarginalBenefit n counts latest arrivals i (cnt + (Znth j counts 0) ) ) ”
  &&  “ ((cnt + (Znth j counts 0) ) <= m) ”
  &&  “ (0 <= (cnt + (Znth j counts 0) )) ”
  &&  emp
).

Definition solve_entail_wit_12_2_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth j arrivals 0) <= (Znth j latest 0))) (PreH2 : (j < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < (n - 1 ))) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : (0 <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH22 : (((@Zlength Z) (times)) = m)) (PreH23 : (((@Zlength Z) (origins)) = m)) (PreH24 : (((@Zlength Z) (destinations)) = m)) (PreH25 : ((@Forall Z) (Z.le (0)) dist )) (PreH26 : ((@Forall Z) (Z.ge (100)) dist )) (PreH27 : ((@Forall Z) (Z.le (0)) times )) (PreH28 : ((@Forall Z) (Z.ge (100000)) times )) (PreH29 : ((@Forall Z) (Z.le (1)) origins )) (PreH30 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH31 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH32 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : (((@Zlength Z) (arrivals)) = n)) (PreH36 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH37 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH38 : ((@Forall Z) (Z.le (0)) latest )) (PreH39 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH40 : ((@Forall Z) (Z.le (0)) counts )) (PreH41 : ((@Forall Z) (Z.ge (m)) counts )) (PreH42 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH43 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (EdgeMarginalBenefit n counts latest arrivals i (cnt + (Znth j counts 0) ) )
.

Definition solve_entail_wit_12_2_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth j arrivals 0) <= (Znth j latest 0))) (PreH2 : (j < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < (n - 1 ))) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : (0 <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH22 : (((@Zlength Z) (times)) = m)) (PreH23 : (((@Zlength Z) (origins)) = m)) (PreH24 : (((@Zlength Z) (destinations)) = m)) (PreH25 : ((@Forall Z) (Z.le (0)) dist )) (PreH26 : ((@Forall Z) (Z.ge (100)) dist )) (PreH27 : ((@Forall Z) (Z.le (0)) times )) (PreH28 : ((@Forall Z) (Z.ge (100000)) times )) (PreH29 : ((@Forall Z) (Z.le (1)) origins )) (PreH30 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH31 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH32 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : (((@Zlength Z) (arrivals)) = n)) (PreH36 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH37 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH38 : ((@Forall Z) (Z.le (0)) latest )) (PreH39 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH40 : ((@Forall Z) (Z.le (0)) counts )) (PreH41 : ((@Forall Z) (Z.ge (m)) counts )) (PreH42 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH43 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  ((cnt + (Znth j counts 0) ) <= m)
.

Definition solve_entail_wit_12_2_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth j arrivals 0) <= (Znth j latest 0))) (PreH2 : (j < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i < (n - 1 ))) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : (0 <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH22 : (((@Zlength Z) (times)) = m)) (PreH23 : (((@Zlength Z) (origins)) = m)) (PreH24 : (((@Zlength Z) (destinations)) = m)) (PreH25 : ((@Forall Z) (Z.le (0)) dist )) (PreH26 : ((@Forall Z) (Z.ge (100)) dist )) (PreH27 : ((@Forall Z) (Z.le (0)) times )) (PreH28 : ((@Forall Z) (Z.ge (100000)) times )) (PreH29 : ((@Forall Z) (Z.le (1)) origins )) (PreH30 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH31 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH32 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : (((@Zlength Z) (arrivals)) = n)) (PreH36 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH37 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH38 : ((@Forall Z) (Z.le (0)) latest )) (PreH39 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH40 : ((@Forall Z) (Z.le (0)) counts )) (PreH41 : ((@Forall Z) (Z.ge (m)) counts )) (PreH42 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH43 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (0 <= (cnt + (Znth j counts 0) ))
.

Definition solve_entail_wit_13_1 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (current_dist_2: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_2: (@list Z)) ,
  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n - 1 )) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= m) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < (i + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (current_dist_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (latest_2)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = n) ”
  &&  “ (((@Zlength Z) (arrivals_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals_2 ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2 ) ”
  &&  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 (i + 1 ) cnt i ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist_2 )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  TT && emp 
|--
  “ (EdgeChoicePrefix n current_dist counts latest arrivals (i + 1 ) cnt i ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist ) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (current_dist)) = (n - 1 )) ”
  &&  emp
).

Definition solve_entail_wit_13_1_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  (EdgeChoicePrefix n current_dist counts latest arrivals (i + 1 ) cnt i )
.

Definition solve_entail_wit_13_1_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.ge (200000)) arrivals )
.

Definition solve_entail_wit_13_1_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.le (0)) arrivals )
.

Definition solve_entail_wit_13_1_split_goal_4 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.ge (m)) counts )
.

Definition solve_entail_wit_13_1_split_goal_5 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.le (0)) counts )
.

Definition solve_entail_wit_13_1_split_goal_6 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.ge (100000)) latest )
.

Definition solve_entail_wit_13_1_split_goal_7 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.le (0)) latest )
.

Definition solve_entail_wit_13_1_split_goal_8 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.ge (100)) current_dist )
.

Definition solve_entail_wit_13_1_split_goal_9 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.le (0)) current_dist )
.

Definition solve_entail_wit_13_1_split_goal_10 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  (((@Zlength Z) (arrivals)) = n)
.

Definition solve_entail_wit_13_1_split_goal_11 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  (((@Zlength Z) (counts)) = n)
.

Definition solve_entail_wit_13_1_split_goal_12 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  (((@Zlength Z) (latest)) = n)
.

Definition solve_entail_wit_13_1_split_goal_13 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best < cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  (((@Zlength Z) (current_dist)) = (n - 1 ))
.

Definition solve_entail_wit_13_2 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (current_dist_2: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_2: (@list Z)) ,
  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= m) ”
  &&  “ ((-1) <= pos) ”
  &&  “ (pos < (i + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (current_dist_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (latest_2)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = n) ”
  &&  “ (((@Zlength Z) (arrivals_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals_2 ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2 ) ”
  &&  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 (i + 1 ) best pos ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist_2 )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  TT && emp 
|--
  “ (EdgeChoicePrefix n current_dist counts latest arrivals (i + 1 ) best pos ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist ) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (current_dist)) = (n - 1 )) ”
  &&  emp
).

Definition solve_entail_wit_13_2_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  (EdgeChoicePrefix n current_dist counts latest arrivals (i + 1 ) best pos )
.

Definition solve_entail_wit_13_2_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.ge (200000)) arrivals )
.

Definition solve_entail_wit_13_2_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.le (0)) arrivals )
.

Definition solve_entail_wit_13_2_split_goal_4 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.ge (m)) counts )
.

Definition solve_entail_wit_13_2_split_goal_5 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.le (0)) counts )
.

Definition solve_entail_wit_13_2_split_goal_6 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.ge (100000)) latest )
.

Definition solve_entail_wit_13_2_split_goal_7 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.le (0)) latest )
.

Definition solve_entail_wit_13_2_split_goal_8 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.ge (100)) current_dist )
.

Definition solve_entail_wit_13_2_split_goal_9 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  ((@Forall Z) (Z.le (0)) current_dist )
.

Definition solve_entail_wit_13_2_split_goal_10 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  (((@Zlength Z) (arrivals)) = n)
.

Definition solve_entail_wit_13_2_split_goal_11 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  (((@Zlength Z) (counts)) = n)
.

Definition solve_entail_wit_13_2_split_goal_12 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  (((@Zlength Z) (latest)) = n)
.

Definition solve_entail_wit_13_2_split_goal_13 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (cnt: Z) (best: Z) (pos: Z) (j: Z)  (PreH1 : (best >= cnt)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt )),
  (((@Zlength Z) (current_dist)) = (n - 1 ))
.

Definition solve_entail_wit_13_3 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth i current_dist 0) <= 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (current_dist_2: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_2: (@list Z)) ,
  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= m) ”
  &&  “ ((-1) <= pos) ”
  &&  “ (pos < (i + 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (current_dist_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (latest_2)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = n) ”
  &&  “ (((@Zlength Z) (arrivals_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals_2 ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2 ) ”
  &&  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 (i + 1 ) best pos ) ”
  &&  (IntArray.full d (n - 1 ) current_dist_2 )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth i current_dist 0) <= 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  TT && emp 
|--
  “ (EdgeChoicePrefix n current_dist counts latest arrivals (i + 1 ) best pos ) ”
  &&  emp
).

Definition solve_entail_wit_13_3_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : ((Znth i current_dist 0) <= 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (EdgeChoicePrefix n current_dist counts latest arrivals (i + 1 ) best pos )
.

Definition solve_entail_wit_14 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best <> 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) ((@replace_Znth Z) (pos) (((Znth pos current_dist 0) - 1 )) (current_dist)) )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (old_dist: (@list Z))  (old_arrivals: (@list Z))  (new_dist: (@list Z))  (new_arrivals: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < (n - 1 )) ”
  &&  “ (0 < best) ”
  &&  “ (best <= m) ”
  &&  “ ((pos + 1 ) <= (pos + 1 )) ”
  &&  “ ((pos + 1 ) <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (old_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (new_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (old_arrivals)) = n) ”
  &&  “ (((@Zlength Z) (new_arrivals)) = n) ”
  &&  “ (((@Zlength Z) (latest_2)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) new_dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) new_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) new_arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) new_arrivals ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations old_dist latest_2 counts_2 old_arrivals ) ”
  &&  “ (BestBoostChoice n old_dist counts_2 latest_2 old_arrivals best pos ) ”
  &&  “ (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest_2 pos (pos + 1 ) ) ”
  &&  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n new_arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best <> 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  TT && emp 
|--
  EX (old_dist: (@list Z)) ,
  “ (0 <= pos) ”
  &&  “ (pos < (((@Zlength Z) (latest)) - 1 )) ”
  &&  “ (0 < best) ”
  &&  “ ((pos + 1 ) <= (pos + 1 )) ”
  &&  “ ((pos + 1 ) <= ((@Zlength Z) (latest))) ”
  &&  “ (((@Zlength Z) (old_dist)) = (((@Zlength Z) (latest)) - 1 )) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (pos) (((Znth pos current_dist 0) - 1 )) (current_dist)))) = (((@Zlength Z) (latest)) - 1 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (pos) (((Znth pos current_dist 0) - 1 )) (current_dist)) ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) ((@replace_Znth Z) (pos) (((Znth pos current_dist 0) - 1 )) (current_dist)) ) ”
  &&  “ (BoosterProgress ((@Zlength Z) (latest)) ((@Zlength Z) (times)) k k_2 dist times origins destinations old_dist latest counts latest ) ”
  &&  “ (BestBoostChoice ((@Zlength Z) (latest)) old_dist counts latest latest best pos ) ”
  &&  “ (ArrivalRepairProgress ((@Zlength Z) (latest)) old_dist latest ((@replace_Znth Z) (pos) (((Znth pos current_dist 0) - 1 )) (current_dist)) arrivals latest pos (pos + 1 ) ) ”
  &&  emp
).

Definition solve_entail_wit_15 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) 0) >= (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= pos)) (PreH7 : (pos < (n - 1 ))) (PreH8 : (0 < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (old_arrivals)) = n)) (PreH30 : (((@Zlength Z) (new_arrivals)) = n)) (PreH31 : (((@Zlength Z) (latest)) = n)) (PreH32 : (((@Zlength Z) (counts)) = n)) (PreH33 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH34 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (m)) counts )) (PreH39 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH40 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full ( &( "arr" ) ) n ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) )
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (old_dist_2: (@list Z))  (old_arrivals_2: (@list Z))  (new_dist_2: (@list Z))  (new_arrivals_2: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < (n - 1 )) ”
  &&  “ (0 < best) ”
  &&  “ (best <= m) ”
  &&  “ ((pos + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (old_dist_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (new_dist_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (old_arrivals_2)) = n) ”
  &&  “ (((@Zlength Z) (new_arrivals_2)) = n) ”
  &&  “ (((@Zlength Z) (latest_2)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) new_dist_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) new_dist_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) new_arrivals_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) new_arrivals_2 ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations old_dist_2 latest_2 counts_2 old_arrivals_2 ) ”
  &&  “ (BestBoostChoice n old_dist_2 counts_2 latest_2 old_arrivals_2 best pos ) ”
  &&  “ (ArrivalRepairProgress n old_dist_2 old_arrivals_2 new_dist_2 new_arrivals_2 latest_2 pos (i + 1 ) ) ”
  &&  (IntArray.full d (n - 1 ) new_dist_2 )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n new_arrivals_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) 0) >= (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= pos)) (PreH7 : (pos < (n - 1 ))) (PreH8 : (0 < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (old_arrivals)) = n)) (PreH30 : (((@Zlength Z) (new_arrivals)) = n)) (PreH31 : (((@Zlength Z) (latest)) = n)) (PreH32 : (((@Zlength Z) (counts)) = n)) (PreH33 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH34 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (m)) counts )) (PreH39 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH40 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  TT && emp 
|--
  EX (old_dist_2: (@list Z)) ,
  “ ((pos + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (old_arrivals))) ”
  &&  “ (((@Zlength Z) (old_dist_2)) = (((@Zlength Z) (old_arrivals)) - 1 )) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)))) = ((@Zlength Z) (old_arrivals))) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) ) ”
  &&  “ (BoosterProgress ((@Zlength Z) (old_arrivals)) ((@Zlength Z) (times)) k k_2 dist times origins destinations old_dist_2 latest counts old_arrivals ) ”
  &&  “ (BestBoostChoice ((@Zlength Z) (old_arrivals)) old_dist_2 counts latest old_arrivals best pos ) ”
  &&  “ (ArrivalRepairProgress ((@Zlength Z) (old_arrivals)) old_dist_2 old_arrivals new_dist ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) latest pos (i + 1 ) ) ”
  &&  emp
).

Definition solve_entail_wit_16_1 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= pos)) (PreH6 : (pos < (n - 1 ))) (PreH7 : (0 < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1 ) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (old_arrivals)) = n)) (PreH29 : (((@Zlength Z) (new_arrivals)) = n)) (PreH30 : (((@Zlength Z) (latest)) = n)) (PreH31 : (((@Zlength Z) (counts)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n new_arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (current_dist: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals: (@list Z)) ,
  “ (0 <= (k_2 - 1 )) ”
  &&  “ ((k_2 - 1 ) <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (current_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (latest_2)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = n) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals ) ”
  &&  “ (BoosterProgress n m k (k_2 - 1 ) dist times origins destinations current_dist latest_2 counts_2 arrivals ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= pos)) (PreH6 : (pos < (n - 1 ))) (PreH7 : (0 < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1 ) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (old_arrivals)) = n)) (PreH29 : (((@Zlength Z) (new_arrivals)) = n)) (PreH30 : (((@Zlength Z) (latest)) = n)) (PreH31 : (((@Zlength Z) (counts)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  TT && emp 
|--
  “ (BoosterProgress n m k (k_2 - 1 ) dist times origins destinations new_dist latest counts new_arrivals ) ”
  &&  emp
).

Definition solve_entail_wit_16_1_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= pos)) (PreH6 : (pos < (n - 1 ))) (PreH7 : (0 < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1 ) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (old_arrivals)) = n)) (PreH29 : (((@Zlength Z) (new_arrivals)) = n)) (PreH30 : (((@Zlength Z) (latest)) = n)) (PreH31 : (((@Zlength Z) (counts)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (BoosterProgress n m k (k_2 - 1 ) dist times origins destinations new_dist latest counts new_arrivals )
.

Definition solve_entail_wit_16_2 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) 0) < (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= pos)) (PreH7 : (pos < (n - 1 ))) (PreH8 : (0 < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (old_arrivals)) = n)) (PreH30 : (((@Zlength Z) (new_arrivals)) = n)) (PreH31 : (((@Zlength Z) (latest)) = n)) (PreH32 : (((@Zlength Z) (counts)) = n)) (PreH33 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH34 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (m)) counts )) (PreH39 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH40 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full ( &( "arr" ) ) n ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) )
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (current_dist: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals: (@list Z)) ,
  “ (0 <= (k_2 - 1 )) ”
  &&  “ ((k_2 - 1 ) <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (current_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (latest_2)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = n) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals ) ”
  &&  “ (BoosterProgress n m k (k_2 - 1 ) dist times origins destinations current_dist latest_2 counts_2 arrivals ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) 0) < (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= pos)) (PreH7 : (pos < (n - 1 ))) (PreH8 : (0 < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (old_arrivals)) = n)) (PreH30 : (((@Zlength Z) (new_arrivals)) = n)) (PreH31 : (((@Zlength Z) (latest)) = n)) (PreH32 : (((@Zlength Z) (counts)) = n)) (PreH33 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH34 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (m)) counts )) (PreH39 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH40 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  TT && emp 
|--
  “ (BoosterProgress n m k (k_2 - 1 ) dist times origins destinations new_dist latest counts ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)))) = n) ”
  &&  emp
).

Definition solve_entail_wit_16_2_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) 0) < (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= pos)) (PreH7 : (pos < (n - 1 ))) (PreH8 : (0 < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (old_arrivals)) = n)) (PreH30 : (((@Zlength Z) (new_arrivals)) = n)) (PreH31 : (((@Zlength Z) (latest)) = n)) (PreH32 : (((@Zlength Z) (counts)) = n)) (PreH33 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH34 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (m)) counts )) (PreH39 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH40 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (BoosterProgress n m k (k_2 - 1 ) dist times origins destinations new_dist latest counts ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) )
.

Definition solve_entail_wit_16_2_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) 0) < (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= pos)) (PreH7 : (pos < (n - 1 ))) (PreH8 : (0 < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (old_arrivals)) = n)) (PreH30 : (((@Zlength Z) (new_arrivals)) = n)) (PreH31 : (((@Zlength Z) (latest)) = n)) (PreH32 : (((@Zlength Z) (counts)) = n)) (PreH33 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH34 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (m)) counts )) (PreH39 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH40 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  ((@Forall Z) (Z.ge (200000)) ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) )
.

Definition solve_entail_wit_16_2_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) 0) < (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= pos)) (PreH7 : (pos < (n - 1 ))) (PreH8 : (0 < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (old_arrivals)) = n)) (PreH30 : (((@Zlength Z) (new_arrivals)) = n)) (PreH31 : (((@Zlength Z) (latest)) = n)) (PreH32 : (((@Zlength Z) (counts)) = n)) (PreH33 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH34 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (m)) counts )) (PreH39 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH40 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) )
.

Definition solve_entail_wit_16_2_split_goal_4 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) 0) < (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= pos)) (PreH7 : (pos < (n - 1 ))) (PreH8 : (0 < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (old_arrivals)) = n)) (PreH30 : (((@Zlength Z) (new_arrivals)) = n)) (PreH31 : (((@Zlength Z) (latest)) = n)) (PreH32 : (((@Zlength Z) (counts)) = n)) (PreH33 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH34 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (m)) counts )) (PreH39 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH40 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (((@Zlength Z) (((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)))) = n)
.

Definition solve_entail_wit_17_1 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z)  (PreH1 : (k_2 <= 0)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (times)) = m)) (PreH11 : (((@Zlength Z) (origins)) = m)) (PreH12 : (((@Zlength Z) (destinations)) = m)) (PreH13 : ((@Forall Z) (Z.le (0)) dist )) (PreH14 : ((@Forall Z) (Z.ge (100)) dist )) (PreH15 : ((@Forall Z) (Z.le (0)) times )) (PreH16 : ((@Forall Z) (Z.ge (100000)) times )) (PreH17 : ((@Forall Z) (Z.le (1)) origins )) (PreH18 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH19 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH20 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : (((@Zlength Z) (arrivals)) = n)) (PreH24 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH31 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )),
  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (final_dist: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_2: (@list Z)) ,
  “ (0 <= k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (0 * 200000 )) ”
  &&  “ (0 <= 2000000000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (OptimizedBusState n m k dist times origins destinations final_dist latest_2 counts_2 arrivals_2 ) ”
  &&  “ (((@Zlength Z) (arrivals_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) destinations ) ”
  &&  “ (TravelSumPrefix m times destinations arrivals_2 0 0 ) ”
  &&  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z)  (PreH1 : (k_2 <= 0)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (times)) = m)) (PreH11 : (((@Zlength Z) (origins)) = m)) (PreH12 : (((@Zlength Z) (destinations)) = m)) (PreH13 : ((@Forall Z) (Z.le (0)) dist )) (PreH14 : ((@Forall Z) (Z.ge (100)) dist )) (PreH15 : ((@Forall Z) (Z.le (0)) times )) (PreH16 : ((@Forall Z) (Z.ge (100000)) times )) (PreH17 : ((@Forall Z) (Z.le (1)) origins )) (PreH18 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH19 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH20 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : (((@Zlength Z) (arrivals)) = n)) (PreH24 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH31 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )),
  TT && emp 
|--
  “ (TravelSumPrefix m times destinations arrivals 0 0 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) destinations ) ”
  &&  “ (OptimizedBusState n m k dist times origins destinations current_dist latest counts arrivals ) ”
  &&  emp
).

Definition solve_entail_wit_17_1_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z)  (PreH1 : (k_2 <= 0)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (times)) = m)) (PreH11 : (((@Zlength Z) (origins)) = m)) (PreH12 : (((@Zlength Z) (destinations)) = m)) (PreH13 : ((@Forall Z) (Z.le (0)) dist )) (PreH14 : ((@Forall Z) (Z.ge (100)) dist )) (PreH15 : ((@Forall Z) (Z.le (0)) times )) (PreH16 : ((@Forall Z) (Z.ge (100000)) times )) (PreH17 : ((@Forall Z) (Z.le (1)) origins )) (PreH18 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH19 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH20 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : (((@Zlength Z) (arrivals)) = n)) (PreH24 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH31 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )),
  (TravelSumPrefix m times destinations arrivals 0 0 )
.

Definition solve_entail_wit_17_1_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z)  (PreH1 : (k_2 <= 0)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (times)) = m)) (PreH11 : (((@Zlength Z) (origins)) = m)) (PreH12 : (((@Zlength Z) (destinations)) = m)) (PreH13 : ((@Forall Z) (Z.le (0)) dist )) (PreH14 : ((@Forall Z) (Z.ge (100)) dist )) (PreH15 : ((@Forall Z) (Z.le (0)) times )) (PreH16 : ((@Forall Z) (Z.ge (100000)) times )) (PreH17 : ((@Forall Z) (Z.le (1)) origins )) (PreH18 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH19 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH20 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : (((@Zlength Z) (arrivals)) = n)) (PreH24 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH31 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )),
  ((@Forall Z) (Z.le (1)) destinations )
.

Definition solve_entail_wit_17_1_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z)  (PreH1 : (k_2 <= 0)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (times)) = m)) (PreH11 : (((@Zlength Z) (origins)) = m)) (PreH12 : (((@Zlength Z) (destinations)) = m)) (PreH13 : ((@Forall Z) (Z.le (0)) dist )) (PreH14 : ((@Forall Z) (Z.ge (100)) dist )) (PreH15 : ((@Forall Z) (Z.le (0)) times )) (PreH16 : ((@Forall Z) (Z.ge (100000)) times )) (PreH17 : ((@Forall Z) (Z.le (1)) origins )) (PreH18 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH19 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH20 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : (((@Zlength Z) (arrivals)) = n)) (PreH24 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH31 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )),
  (OptimizedBusState n m k dist times origins destinations current_dist latest counts arrivals )
.

Definition solve_entail_wit_17_2 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (pos < 0)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (final_dist: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_2: (@list Z)) ,
  “ (0 <= k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (0 * 200000 )) ”
  &&  “ (0 <= 2000000000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (OptimizedBusState n m k dist times origins destinations final_dist latest_2 counts_2 arrivals_2 ) ”
  &&  “ (((@Zlength Z) (arrivals_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) destinations ) ”
  &&  “ (TravelSumPrefix m times destinations arrivals_2 0 0 ) ”
  &&  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (pos < 0)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  TT && emp 
|--
  “ (TravelSumPrefix m times destinations arrivals 0 0 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) destinations ) ”
  &&  “ (OptimizedBusState n m k dist times origins destinations current_dist latest counts arrivals ) ”
  &&  emp
).

Definition solve_entail_wit_17_2_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (pos < 0)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (TravelSumPrefix m times destinations arrivals 0 0 )
.

Definition solve_entail_wit_17_2_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (pos < 0)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  ((@Forall Z) (Z.le (1)) destinations )
.

Definition solve_entail_wit_17_2_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (pos < 0)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : (0 < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : (0 <= i)) (PreH7 : (i <= (n - 1 ))) (PreH8 : (0 <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH17 : (((@Zlength Z) (times)) = m)) (PreH18 : (((@Zlength Z) (origins)) = m)) (PreH19 : (((@Zlength Z) (destinations)) = m)) (PreH20 : ((@Forall Z) (Z.le (0)) dist )) (PreH21 : ((@Forall Z) (Z.ge (100)) dist )) (PreH22 : ((@Forall Z) (Z.le (0)) times )) (PreH23 : ((@Forall Z) (Z.ge (100000)) times )) (PreH24 : ((@Forall Z) (Z.le (1)) origins )) (PreH25 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH26 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH27 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (latest)) = n)) (PreH29 : (((@Zlength Z) (counts)) = n)) (PreH30 : (((@Zlength Z) (arrivals)) = n)) (PreH31 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH32 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (m)) counts )) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (OptimizedBusState n m k dist times origins destinations current_dist latest counts arrivals )
.

Definition solve_entail_wit_17_3 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best = 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (final_dist: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_2: (@list Z)) ,
  “ (0 <= k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (0 * 200000 )) ”
  &&  “ (0 <= 2000000000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (OptimizedBusState n m k dist times origins destinations final_dist latest_2 counts_2 arrivals_2 ) ”
  &&  “ (((@Zlength Z) (arrivals_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) destinations ) ”
  &&  “ (TravelSumPrefix m times destinations arrivals_2 0 0 ) ”
  &&  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best = 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  TT && emp 
|--
  “ (TravelSumPrefix m times destinations arrivals 0 0 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) destinations ) ”
  &&  “ (OptimizedBusState n m k dist times origins destinations current_dist latest counts arrivals ) ”
  &&  emp
).

Definition solve_entail_wit_17_3_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best = 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (TravelSumPrefix m times destinations arrivals 0 0 )
.

Definition solve_entail_wit_17_3_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best = 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  ((@Forall Z) (Z.le (1)) destinations )
.

Definition solve_entail_wit_17_3_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best = 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (OptimizedBusState n m k dist times origins destinations current_dist latest counts arrivals )
.

Definition solve_entail_wit_18 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= m)) (PreH7 : (0 <= ans)) (PreH8 : (ans <= (i * 200000 ))) (PreH9 : (ans <= 2000000000)) (PreH10 : (2 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 10000)) (PreH14 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (times)) = m)) (PreH16 : (((@Zlength Z) (origins)) = m)) (PreH17 : (((@Zlength Z) (destinations)) = m)) (PreH18 : ((@Forall Z) (Z.le (0)) dist )) (PreH19 : ((@Forall Z) (Z.ge (100)) dist )) (PreH20 : ((@Forall Z) (Z.le (0)) times )) (PreH21 : ((@Forall Z) (Z.ge (100000)) times )) (PreH22 : ((@Forall Z) (Z.le (1)) origins )) (PreH23 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH24 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH25 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH26 : (((@Zlength Z) (arrivals)) = n)) (PreH27 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH28 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH29 : ((@Forall Z) (Z.le (1)) destinations )) (PreH30 : (TravelSumPrefix m times destinations arrivals i ans )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n) ”
  &&  “ (ans <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (ans >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (m >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < m) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= (i * 200000 )) ”
  &&  “ (ans <= 2000000000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals ) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.le (1)) destinations ) ”
  &&  “ (TravelSumPrefix m times destinations arrivals i ans ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |->_)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (ans <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (k_2 <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  TT && emp 
|--
  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n) ”
  &&  “ (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  emp
).

Definition solve_entail_wit_18_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (ans <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (k_2 <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)
.

Definition solve_entail_wit_18_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (ans <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (k_2 <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))
.

Definition solve_entail_wit_19 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full t m times )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full b m destinations )
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (final_dist_2: (@list Z))  (latest_2: (@list Z))  (counts_2: (@list Z))  (arrivals_2: (@list Z)) ,
  “ (0 <= k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= ((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) )) ”
  &&  “ (((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) ) <= ((i + 1 ) * 200000 )) ”
  &&  “ (((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) ) <= 2000000000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (OptimizedBusState n m k dist times origins destinations final_dist_2 latest_2 counts_2 arrivals_2 ) ”
  &&  “ (((@Zlength Z) (arrivals_2)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) destinations ) ”
  &&  “ (TravelSumPrefix m times destinations arrivals_2 (i + 1 ) ((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) ) ) ”
  &&  (IntArray.full d (n - 1 ) final_dist_2 )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest_2 )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts_2 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals_2 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  TT && emp 
|--
  “ (TravelSumPrefix m times destinations arrivals (i + 1 ) ((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) ) ) ”
  &&  “ (((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) ) <= 2000000000) ”
  &&  “ (((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) ) <= ((i + 1 ) * 200000 )) ”
  &&  “ (0 <= ((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) )) ”
  &&  emp
).

Definition solve_entail_wit_19_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (TravelSumPrefix m times destinations arrivals (i + 1 ) ((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) ) )
.

Definition solve_entail_wit_19_split_goal_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) ) <= 2000000000)
.

Definition solve_entail_wit_19_split_goal_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) ) <= ((i + 1 ) * 200000 ))
.

Definition solve_entail_wit_19_split_goal_4 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (0 <= ((ans + (Znth ((Znth i destinations 0) - 1 ) arrivals 0) ) - (Znth i times 0) ))
.

Definition solve_entail_wit_20 :=
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= m)) (PreH7 : (0 <= ans)) (PreH8 : (ans <= (i * 200000 ))) (PreH9 : (ans <= 2000000000)) (PreH10 : (2 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 10000)) (PreH14 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (times)) = m)) (PreH16 : (((@Zlength Z) (origins)) = m)) (PreH17 : (((@Zlength Z) (destinations)) = m)) (PreH18 : ((@Forall Z) (Z.le (0)) dist )) (PreH19 : ((@Forall Z) (Z.ge (100)) dist )) (PreH20 : ((@Forall Z) (Z.le (0)) times )) (PreH21 : ((@Forall Z) (Z.ge (100000)) times )) (PreH22 : ((@Forall Z) (Z.le (1)) origins )) (PreH23 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH24 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH25 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH26 : (((@Zlength Z) (arrivals)) = n)) (PreH27 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH28 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH29 : ((@Forall Z) (Z.le (1)) destinations )) (PreH30 : (TravelSumPrefix m times destinations arrivals i ans )),
  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  EX (final_dist_2: (@list Z)) ,
  “ (SightseeingMinimumTotal n m k dist times origins destinations ans ) ”
  &&  (IntArray.full d (n - 1 ) final_dist_2 )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_full ( &( "late" ) ) 1000 )
  **  (IntArray.undef_full ( &( "off" ) ) 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) 1000 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
) \/
(
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= m)) (PreH7 : (0 <= ans)) (PreH8 : (ans <= (i * 200000 ))) (PreH9 : (ans <= 2000000000)) (PreH10 : (2 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 10000)) (PreH14 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (times)) = m)) (PreH16 : (((@Zlength Z) (origins)) = m)) (PreH17 : (((@Zlength Z) (destinations)) = m)) (PreH18 : ((@Forall Z) (Z.le (0)) dist )) (PreH19 : ((@Forall Z) (Z.ge (100)) dist )) (PreH20 : ((@Forall Z) (Z.le (0)) times )) (PreH21 : ((@Forall Z) (Z.ge (100000)) times )) (PreH22 : ((@Forall Z) (Z.le (1)) origins )) (PreH23 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH24 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH25 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH26 : (((@Zlength Z) (arrivals)) = n)) (PreH27 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH28 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH29 : ((@Forall Z) (Z.le (1)) destinations )) (PreH30 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (SightseeingMinimumTotal n m k dist times origins destinations ans ) ”
  &&  (IntArray.undef_full ( &( "late" ) ) 1000 )
  **  (IntArray.undef_full ( &( "off" ) ) 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) 1000 )
).

Definition solve_entail_wit_20_split_goal_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= m)) (PreH7 : (0 <= ans)) (PreH8 : (ans <= (i * 200000 ))) (PreH9 : (ans <= 2000000000)) (PreH10 : (2 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 10000)) (PreH14 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (times)) = m)) (PreH16 : (((@Zlength Z) (origins)) = m)) (PreH17 : (((@Zlength Z) (destinations)) = m)) (PreH18 : ((@Forall Z) (Z.le (0)) dist )) (PreH19 : ((@Forall Z) (Z.ge (100)) dist )) (PreH20 : ((@Forall Z) (Z.le (0)) times )) (PreH21 : ((@Forall Z) (Z.ge (100000)) times )) (PreH22 : ((@Forall Z) (Z.le (1)) origins )) (PreH23 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH24 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH25 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH26 : (((@Zlength Z) (arrivals)) = n)) (PreH27 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH28 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH29 : ((@Forall Z) (Z.le (1)) destinations )) (PreH30 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (SightseeingMinimumTotal n m k dist times origins destinations ans ) ”
.

Definition solve_entail_wit_20_split_goal_spatial :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= m)) (PreH7 : (0 <= ans)) (PreH8 : (ans <= (i * 200000 ))) (PreH9 : (ans <= 2000000000)) (PreH10 : (2 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 10000)) (PreH14 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (times)) = m)) (PreH16 : (((@Zlength Z) (origins)) = m)) (PreH17 : (((@Zlength Z) (destinations)) = m)) (PreH18 : ((@Forall Z) (Z.le (0)) dist )) (PreH19 : ((@Forall Z) (Z.ge (100)) dist )) (PreH20 : ((@Forall Z) (Z.le (0)) times )) (PreH21 : ((@Forall Z) (Z.ge (100000)) times )) (PreH22 : ((@Forall Z) (Z.le (1)) origins )) (PreH23 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH24 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH25 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH26 : (((@Zlength Z) (arrivals)) = n)) (PreH27 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH28 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH29 : ((@Forall Z) (Z.le (1)) destinations )) (PreH30 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  (IntArray.undef_full ( &( "late" ) ) 1000 )
  **  (IntArray.undef_full ( &( "off" ) ) 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) 1000 )
.

Definition solve_return_wit_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (ans: Z)  (PreH1 : (SightseeingMinimumTotal n m k dist times origins destinations ans )),
  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
|--
  EX (final_dist_2: (@list Z)) ,
  “ (SightseeingMinimumTotal n m k dist times origins destinations ans ) ”
  &&  (IntArray.full d (n - 1 ) final_dist_2 )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
.

Definition solve_partial_solve_wit_1 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.seg ( &( "late" ) ) 0 i latest_prefix )
  **  (IntArray.undef_seg ( &( "late" ) ) i n )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.seg ( &( "off" ) ) 0 i counts_prefix )
  **  (IntArray.undef_seg ( &( "off" ) ) i n )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (latest_prefix)) = i) ”
  &&  “ (((@Zlength Z) (counts_prefix)) = i) ”
  &&  “ (WorkspacesZeroPrefix latest_prefix counts_prefix i ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  (((( &( "late" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "late" ) ) (i + 1 ) n )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.seg ( &( "late" ) ) 0 i latest_prefix )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.seg ( &( "off" ) ) 0 i counts_prefix )
  **  (IntArray.undef_seg ( &( "off" ) ) i n )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_2 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest_prefix: (@list Z)) (counts_prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (latest_prefix)) = i)) (PreH5 : (((@Zlength Z) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i )) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)),
  (IntArray.seg ( &( "late" ) ) 0 (i + 1 ) ((@app Z) (latest_prefix) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "late" ) ) (i + 1 ) n )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.seg ( &( "off" ) ) 0 i counts_prefix )
  **  (IntArray.undef_seg ( &( "off" ) ) i n )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (latest_prefix)) = i) ”
  &&  “ (((@Zlength Z) (counts_prefix)) = i) ”
  &&  “ (WorkspacesZeroPrefix latest_prefix counts_prefix i ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  (((( &( "off" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "off" ) ) (i + 1 ) n )
  **  (IntArray.seg ( &( "late" ) ) 0 (i + 1 ) ((@app Z) (latest_prefix) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "late" ) ) (i + 1 ) n )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.seg ( &( "off" ) ) 0 i counts_prefix )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_3 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) counts ) ”
  &&  “ (PassengerAggregationPrefix n m times origins destinations i latest counts ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i origins 0))
  **  (IntArray.missing_i a i 0 m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_4 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (times)) = m)) (PreH10 : (((@Zlength Z) (origins)) = m)) (PreH11 : (((@Zlength Z) (destinations)) = m)) (PreH12 : ((@Forall Z) (Z.le (0)) dist )) (PreH13 : ((@Forall Z) (Z.ge (100)) dist )) (PreH14 : ((@Forall Z) (Z.le (0)) times )) (PreH15 : ((@Forall Z) (Z.ge (100000)) times )) (PreH16 : ((@Forall Z) (Z.le (1)) origins )) (PreH17 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH18 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH19 : (0 <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Z) (latest)) = n)) (PreH22 : (((@Zlength Z) (counts)) = n)) (PreH23 : ((@Forall Z) (Z.le (0)) latest )) (PreH24 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH25 : ((@Forall Z) (Z.le (0)) counts )) (PreH26 : ((@Forall Z) (Z.ge (i)) counts )) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) counts ) ”
  &&  “ (PassengerAggregationPrefix n m times origins destinations i latest counts ) ”
  &&  (((b + (i * sizeof(INT)))) # Int  |-> (Znth i destinations 0))
  **  (IntArray.missing_i b i 0 m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_5 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) = (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) = (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH7 : (k <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (i < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (0 <= k)) (PreH32 : (k <= 100000)) (PreH33 : (((@Zlength Z) (latest)) = n)) (PreH34 : (((@Zlength Z) (counts)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) latest )) (PreH36 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH37 : ((@Forall Z) (Z.le (0)) counts )) (PreH38 : ((@Forall Z) (Z.ge (i)) counts )) (PreH39 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= (((@Znth Z) (i) (origins) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (origins) (0)) - 1 ) < n) ”
  &&  “ (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (m >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) counts ) ”
  &&  “ (PassengerAggregationPrefix n m times origins destinations i latest counts ) ”
  &&  (((( &( "late" ) ) + ((((@Znth Z) (i) (origins) (0)) - 1 ) * sizeof(INT)))) # Int  |-> (Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0))
  **  (IntArray.missing_i ( &( "late" ) ) (((@Znth Z) (i) (origins) (0)) - 1 ) 0 n latest )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_6 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH3 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH4 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH5 : (k <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (2 <= n)) (PreH15 : (n <= 1000)) (PreH16 : (1 <= m)) (PreH17 : (m <= 10000)) (PreH18 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH19 : (((@Zlength Z) (times)) = m)) (PreH20 : (((@Zlength Z) (origins)) = m)) (PreH21 : (((@Zlength Z) (destinations)) = m)) (PreH22 : ((@Forall Z) (Z.le (0)) dist )) (PreH23 : ((@Forall Z) (Z.ge (100)) dist )) (PreH24 : ((@Forall Z) (Z.le (0)) times )) (PreH25 : ((@Forall Z) (Z.ge (100000)) times )) (PreH26 : ((@Forall Z) (Z.le (1)) origins )) (PreH27 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH28 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH29 : (0 <= k)) (PreH30 : (k <= 100000)) (PreH31 : (((@Zlength Z) (latest)) = n)) (PreH32 : (((@Zlength Z) (counts)) = n)) (PreH33 : ((@Forall Z) (Z.le (0)) latest )) (PreH34 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH35 : ((@Forall Z) (Z.le (0)) counts )) (PreH36 : ((@Forall Z) (Z.ge (i)) counts )) (PreH37 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= (((@Znth Z) (i) (origins) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (origins) (0)) - 1 ) < n) ”
  &&  “ (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (m >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) counts ) ”
  &&  “ (PassengerAggregationPrefix n m times origins destinations i latest counts ) ”
  &&  (((t + (i * sizeof(INT)))) # Int  |-> (Znth i times 0))
  **  (IntArray.missing_i t i 0 m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_7 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0)) ”
  &&  “ (0 <= (((@Znth Z) (i) (origins) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (origins) (0)) - 1 ) < n) ”
  &&  “ (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (m >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) counts ) ”
  &&  “ (PassengerAggregationPrefix n m times origins destinations i latest counts ) ”
  &&  (((t + (i * sizeof(INT)))) # Int  |-> (Znth i times 0))
  **  (IntArray.missing_i t i 0 m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_8 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0)) ”
  &&  “ (0 <= (((@Znth Z) (i) (origins) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (origins) (0)) - 1 ) < n) ”
  &&  “ (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (m >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) counts ) ”
  &&  “ (PassengerAggregationPrefix n m times origins destinations i latest counts ) ”
  &&  (((( &( "late" ) ) + ((((@Znth Z) (i) (origins) (0)) - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "late" ) ) (((@Znth Z) (i) (origins) (0)) - 1 ) 0 n latest )
  **  (IntArray.full t m times )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_9 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "late" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) )
  **  (IntArray.full t m times )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0)) ”
  &&  “ (0 <= (((@Znth Z) (i) (origins) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (origins) (0)) - 1 ) < n) ”
  &&  “ (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (m >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) counts ) ”
  &&  “ (PassengerAggregationPrefix n m times origins destinations i latest counts ) ”
  &&  (((( &( "off" ) ) + ((((@Znth Z) (i) (destinations) (0)) - 1 ) * sizeof(INT)))) # Int  |-> (Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0))
  **  (IntArray.missing_i ( &( "off" ) ) (((@Znth Z) (i) (destinations) (0)) - 1 ) 0 n counts )
  **  (IntArray.full ( &( "late" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) )
  **  (IntArray.full t m times )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_10 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full ( &( "late" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) )
  **  (IntArray.full t m times )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) < (Znth i times 0)) ”
  &&  “ (0 <= (((@Znth Z) (i) (origins) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (origins) (0)) - 1 ) < n) ”
  &&  “ (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (m >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) counts ) ”
  &&  “ (PassengerAggregationPrefix n m times origins destinations i latest counts ) ”
  &&  (((( &( "off" ) ) + ((((@Znth Z) (i) (destinations) (0)) - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "off" ) ) (((@Znth Z) (i) (destinations) (0)) - 1 ) 0 n counts )
  **  (IntArray.full ( &( "late" ) ) n ((@replace_Znth Z) ((((@Znth Z) (i) (origins) (0)) - 1 )) ((Znth i times 0)) (latest)) )
  **  (IntArray.full t m times )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_11 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0)) ”
  &&  “ (0 <= (((@Znth Z) (i) (origins) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (origins) (0)) - 1 ) < n) ”
  &&  “ (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (m >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) counts ) ”
  &&  “ (PassengerAggregationPrefix n m times origins destinations i latest counts ) ”
  &&  (((( &( "off" ) ) + ((((@Znth Z) (i) (destinations) (0)) - 1 ) * sizeof(INT)))) # Int  |-> (Znth (((@Znth Z) (i) (destinations) (0)) - 1 ) counts 0))
  **  (IntArray.missing_i ( &( "off" ) ) (((@Znth Z) (i) (destinations) (0)) - 1 ) 0 n counts )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_12 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0))) (PreH2 : (0 <= (((@Znth Z) (i) (origins) (0)) - 1 ))) (PreH3 : ((((@Znth Z) (i) (origins) (0)) - 1 ) < n)) (PreH4 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH5 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH20 : (((@Zlength Z) (times)) = m)) (PreH21 : (((@Zlength Z) (origins)) = m)) (PreH22 : (((@Zlength Z) (destinations)) = m)) (PreH23 : ((@Forall Z) (Z.le (0)) dist )) (PreH24 : ((@Forall Z) (Z.ge (100)) dist )) (PreH25 : ((@Forall Z) (Z.le (0)) times )) (PreH26 : ((@Forall Z) (Z.ge (100000)) times )) (PreH27 : ((@Forall Z) (Z.le (1)) origins )) (PreH28 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH29 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH30 : (0 <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (i)) counts )) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((Znth (((@Znth Z) (i) (origins) (0)) - 1 ) latest 0) >= (Znth i times 0)) ”
  &&  “ (0 <= (((@Znth Z) (i) (origins) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (origins) (0)) - 1 ) < n) ”
  &&  “ (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (m >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (i)) counts ) ”
  &&  “ (PassengerAggregationPrefix n m times origins destinations i latest counts ) ”
  &&  (((( &( "off" ) ) + ((((@Znth Z) (i) (destinations) (0)) - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "off" ) ) (((@Znth Z) (i) (destinations) (0)) - 1 ) 0 n counts )
  **  (IntArray.full t m times )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.full b m destinations )
  **  (IntArray.full a m origins )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_full ( &( "arr" ) ) n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_13 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts )) (PreH25 : ((@Forall Z) (Z.le (0)) latest )) (PreH26 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH27 : ((@Forall Z) (Z.le (0)) counts )) (PreH28 : ((@Forall Z) (Z.ge (m)) counts )) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.seg ( &( "arr" ) ) 0 i arrivals_prefix )
  **  (IntArray.undef_seg ( &( "arr" ) ) i n )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cur) ”
  &&  “ (cur <= 200000) ”
  &&  “ (((@Zlength Z) (arrivals_prefix)) = i) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (StationSummaryState n m times origins destinations latest counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur ) ”
  &&  (((( &( "arr" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.seg ( &( "arr" ) ) 0 i arrivals_prefix )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_14 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH12 : (((@Zlength Z) (times)) = m)) (PreH13 : (((@Zlength Z) (origins)) = m)) (PreH14 : (((@Zlength Z) (destinations)) = m)) (PreH15 : ((@Forall Z) (Z.le (0)) dist )) (PreH16 : ((@Forall Z) (Z.ge (100)) dist )) (PreH17 : ((@Forall Z) (Z.le (0)) times )) (PreH18 : ((@Forall Z) (Z.ge (100000)) times )) (PreH19 : ((@Forall Z) (Z.le (1)) origins )) (PreH20 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH21 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH22 : (0 <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts )) (PreH25 : ((@Forall Z) (Z.le (0)) latest )) (PreH26 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH27 : ((@Forall Z) (Z.le (0)) counts )) (PreH28 : ((@Forall Z) (Z.ge (m)) counts )) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cur) ”
  &&  “ (cur <= 200000) ”
  &&  “ (((@Zlength Z) (arrivals_prefix)) = i) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (StationSummaryState n m times origins destinations latest counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur ) ”
  &&  (((( &( "late" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i latest 0))
  **  (IntArray.missing_i ( &( "late" ) ) i 0 n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_15 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : (cur < (Znth i latest 0))) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= cur)) (PreH6 : (cur <= 200000)) (PreH7 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH8 : (2 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 10000)) (PreH12 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (times)) = m)) (PreH14 : (((@Zlength Z) (origins)) = m)) (PreH15 : (((@Zlength Z) (destinations)) = m)) (PreH16 : ((@Forall Z) (Z.le (0)) dist )) (PreH17 : ((@Forall Z) (Z.ge (100)) dist )) (PreH18 : ((@Forall Z) (Z.le (0)) times )) (PreH19 : ((@Forall Z) (Z.ge (100000)) times )) (PreH20 : ((@Forall Z) (Z.le (1)) origins )) (PreH21 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH22 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH23 : (0 <= k)) (PreH24 : (k <= 100000)) (PreH25 : (StationSummaryState n m times origins destinations latest counts )) (PreH26 : ((@Forall Z) (Z.le (0)) latest )) (PreH27 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH28 : ((@Forall Z) (Z.le (0)) counts )) (PreH29 : ((@Forall Z) (Z.ge (m)) counts )) (PreH30 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (cur < (Znth i latest 0)) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cur) ”
  &&  “ (cur <= 200000) ”
  &&  “ (((@Zlength Z) (arrivals_prefix)) = i) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (StationSummaryState n m times origins destinations latest counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur ) ”
  &&  (((( &( "late" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i latest 0))
  **  (IntArray.missing_i ( &( "late" ) ) i 0 n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_16 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur < (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) < n) ”
  &&  “ (cur < (Znth i latest 0)) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cur) ”
  &&  “ (cur <= 200000) ”
  &&  “ (((@Zlength Z) (arrivals_prefix)) = i) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (StationSummaryState n m times origins destinations latest counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur ) ”
  &&  (((d + (i * sizeof(INT)))) # Int  |-> (Znth i dist 0))
  **  (IntArray.missing_i d i 0 (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_17 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (latest: (@list Z)) (counts: (@list Z)) (arrivals_prefix: (@list Z)) (i: Z) (cur: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (cur >= (Znth i latest 0))) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Z) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (times)) = m)) (PreH15 : (((@Zlength Z) (origins)) = m)) (PreH16 : (((@Zlength Z) (destinations)) = m)) (PreH17 : ((@Forall Z) (Z.le (0)) dist )) (PreH18 : ((@Forall Z) (Z.ge (100)) dist )) (PreH19 : ((@Forall Z) (Z.le (0)) times )) (PreH20 : ((@Forall Z) (Z.ge (100000)) times )) (PreH21 : ((@Forall Z) (Z.le (1)) origins )) (PreH22 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH23 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH24 : (0 <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts )) (PreH27 : ((@Forall Z) (Z.le (0)) latest )) (PreH28 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH29 : ((@Forall Z) (Z.le (0)) counts )) (PreH30 : ((@Forall Z) (Z.ge (m)) counts )) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur )),
  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) < n) ”
  &&  “ (cur >= (Znth i latest 0)) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cur) ”
  &&  “ (cur <= 200000) ”
  &&  “ (((@Zlength Z) (arrivals_prefix)) = i) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (StationSummaryState n m times origins destinations latest counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur ) ”
  &&  (((d + (i * sizeof(INT)))) # Int  |-> (Znth i dist 0))
  **  (IntArray.missing_i d i 0 (n - 1 ) dist )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.seg ( &( "arr" ) ) 0 (i + 1 ) ((@app Z) (arrivals_prefix) (((@cons Z) (cur) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "arr" ) ) (i + 1 ) n )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_18 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= best)) (PreH8 : (best <= m)) (PreH9 : ((-1) <= pos)) (PreH10 : (pos < i)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (latest)) = n)) (PreH28 : (((@Zlength Z) (counts)) = n)) (PreH29 : (((@Zlength Z) (arrivals)) = n)) (PreH30 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH31 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH32 : ((@Forall Z) (Z.le (0)) latest )) (PreH33 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH34 : ((@Forall Z) (Z.le (0)) counts )) (PreH35 : ((@Forall Z) (Z.ge (m)) counts )) (PreH36 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH37 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH38 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH39 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ ((i + 1 ) < n) ”
  &&  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= m) ”
  &&  “ ((-1) <= pos) ”
  &&  “ (pos < i) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (current_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals ) ”
  &&  “ (EdgeChoicePrefix n current_dist counts latest arrivals i best pos ) ”
  &&  (((d + (i * sizeof(INT)))) # Int  |-> (Znth i current_dist 0))
  **  (IntArray.missing_i d i 0 (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_19 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : (j < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : (0 <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : (((@Zlength Z) (arrivals)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH36 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH37 : ((@Forall Z) (Z.le (0)) latest )) (PreH38 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH39 : ((@Forall Z) (Z.le (0)) counts )) (PreH40 : ((@Forall Z) (Z.ge (m)) counts )) (PreH41 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH42 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (j < n) ”
  &&  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= m) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= m) ”
  &&  “ ((-1) <= pos) ”
  &&  “ (pos < i) ”
  &&  “ (0 < ((@Znth Z) (i) (current_dist) (0))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (current_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals ) ”
  &&  “ (EdgeChoicePrefix n current_dist counts latest arrivals i best pos ) ”
  &&  “ (MarginalBenefitScan counts latest arrivals i j cnt ) ”
  &&  (((( &( "off" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth j counts 0))
  **  (IntArray.missing_i ( &( "off" ) ) j 0 n counts )
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_20 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : (j < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : (0 <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : (((@Zlength Z) (arrivals)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH36 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH37 : ((@Forall Z) (Z.le (0)) latest )) (PreH38 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH39 : ((@Forall Z) (Z.le (0)) counts )) (PreH40 : ((@Forall Z) (Z.ge (m)) counts )) (PreH41 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH42 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (j < n) ”
  &&  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= m) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= m) ”
  &&  “ ((-1) <= pos) ”
  &&  “ (pos < i) ”
  &&  “ (0 < ((@Znth Z) (i) (current_dist) (0))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (current_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals ) ”
  &&  “ (EdgeChoicePrefix n current_dist counts latest arrivals i best pos ) ”
  &&  “ (MarginalBenefitScan counts latest arrivals i j cnt ) ”
  &&  (((( &( "arr" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth j arrivals 0))
  **  (IntArray.missing_i ( &( "arr" ) ) j 0 n arrivals )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_21 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (j: Z) (cnt: Z) (best: Z) (pos: Z)  (PreH1 : (j < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i < (n - 1 ))) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : (0 <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : (0 < ((@Znth Z) (i) (current_dist) (0)))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH21 : (((@Zlength Z) (times)) = m)) (PreH22 : (((@Zlength Z) (origins)) = m)) (PreH23 : (((@Zlength Z) (destinations)) = m)) (PreH24 : ((@Forall Z) (Z.le (0)) dist )) (PreH25 : ((@Forall Z) (Z.ge (100)) dist )) (PreH26 : ((@Forall Z) (Z.le (0)) times )) (PreH27 : ((@Forall Z) (Z.ge (100000)) times )) (PreH28 : ((@Forall Z) (Z.le (1)) origins )) (PreH29 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH30 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH31 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH32 : (((@Zlength Z) (latest)) = n)) (PreH33 : (((@Zlength Z) (counts)) = n)) (PreH34 : (((@Zlength Z) (arrivals)) = n)) (PreH35 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH36 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH37 : ((@Forall Z) (Z.le (0)) latest )) (PreH38 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH39 : ((@Forall Z) (Z.le (0)) counts )) (PreH40 : ((@Forall Z) (Z.ge (m)) counts )) (PreH41 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH42 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt )),
  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (j < n) ”
  &&  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= m) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= m) ”
  &&  “ ((-1) <= pos) ”
  &&  “ (pos < i) ”
  &&  “ (0 < ((@Znth Z) (i) (current_dist) (0))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (current_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals ) ”
  &&  “ (EdgeChoicePrefix n current_dist counts latest arrivals i best pos ) ”
  &&  “ (MarginalBenefitScan counts latest arrivals i j cnt ) ”
  &&  (((( &( "late" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth j latest 0))
  **  (IntArray.missing_i ( &( "late" ) ) j 0 n latest )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_22 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best <> 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (best <> 0) ”
  &&  “ (pos >= 0) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= m) ”
  &&  “ ((-1) <= pos) ”
  &&  “ (pos < i) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (current_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals ) ”
  &&  “ (EdgeChoicePrefix n current_dist counts latest arrivals i best pos ) ”
  &&  (((d + (pos * sizeof(INT)))) # Int  |-> (Znth pos current_dist 0))
  **  (IntArray.missing_i d pos 0 (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_23 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (current_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (best: Z) (pos: Z)  (PreH1 : (best <> 0)) (PreH2 : (pos >= 0)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : (0 <= i)) (PreH8 : (i <= (n - 1 ))) (PreH9 : (0 <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH18 : (((@Zlength Z) (times)) = m)) (PreH19 : (((@Zlength Z) (origins)) = m)) (PreH20 : (((@Zlength Z) (destinations)) = m)) (PreH21 : ((@Forall Z) (Z.le (0)) dist )) (PreH22 : ((@Forall Z) (Z.ge (100)) dist )) (PreH23 : ((@Forall Z) (Z.le (0)) times )) (PreH24 : ((@Forall Z) (Z.ge (100000)) times )) (PreH25 : ((@Forall Z) (Z.le (1)) origins )) (PreH26 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH27 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH28 : (((@Zlength Z) (current_dist)) = (n - 1 ))) (PreH29 : (((@Zlength Z) (latest)) = n)) (PreH30 : (((@Zlength Z) (counts)) = n)) (PreH31 : (((@Zlength Z) (arrivals)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) current_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) current_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals )) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos )),
  (IntArray.full d (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (best <> 0) ”
  &&  “ (pos >= 0) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= m) ”
  &&  “ ((-1) <= pos) ”
  &&  “ (pos < i) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (current_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) current_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals ) ”
  &&  “ (EdgeChoicePrefix n current_dist counts latest arrivals i best pos ) ”
  &&  (((d + (pos * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i d pos 0 (n - 1 ) current_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_24 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= pos)) (PreH6 : (pos < (n - 1 ))) (PreH7 : (0 < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1 ) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (old_arrivals)) = n)) (PreH29 : (((@Zlength Z) (new_arrivals)) = n)) (PreH30 : (((@Zlength Z) (latest)) = n)) (PreH31 : (((@Zlength Z) (counts)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n new_arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (i < n) ”
  &&  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < (n - 1 )) ”
  &&  “ (0 < best) ”
  &&  “ (best <= m) ”
  &&  “ ((pos + 1 ) <= i) ”
  &&  “ (i <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (old_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (new_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (old_arrivals)) = n) ”
  &&  “ (((@Zlength Z) (new_arrivals)) = n) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) new_dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) new_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) new_arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) new_arrivals ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals ) ”
  &&  “ (BestBoostChoice n old_dist counts latest old_arrivals best pos ) ”
  &&  “ (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i ) ”
  &&  (((( &( "arr" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i new_arrivals 0))
  **  (IntArray.missing_i ( &( "arr" ) ) i 0 n new_arrivals )
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_25 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= pos)) (PreH6 : (pos < (n - 1 ))) (PreH7 : (0 < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1 ) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (old_arrivals)) = n)) (PreH29 : (((@Zlength Z) (new_arrivals)) = n)) (PreH30 : (((@Zlength Z) (latest)) = n)) (PreH31 : (((@Zlength Z) (counts)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (IntArray.full ( &( "arr" ) ) n new_arrivals )
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (i < n) ”
  &&  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < (n - 1 )) ”
  &&  “ (0 < best) ”
  &&  “ (best <= m) ”
  &&  “ ((pos + 1 ) <= i) ”
  &&  “ (i <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (old_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (new_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (old_arrivals)) = n) ”
  &&  “ (((@Zlength Z) (new_arrivals)) = n) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) new_dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) new_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) new_arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) new_arrivals ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals ) ”
  &&  “ (BestBoostChoice n old_dist counts latest old_arrivals best pos ) ”
  &&  “ (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i ) ”
  &&  (((( &( "arr" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "arr" ) ) i 0 n new_arrivals )
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_26 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= pos)) (PreH6 : (pos < (n - 1 ))) (PreH7 : (0 < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1 ) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (old_arrivals)) = n)) (PreH29 : (((@Zlength Z) (new_arrivals)) = n)) (PreH30 : (((@Zlength Z) (latest)) = n)) (PreH31 : (((@Zlength Z) (counts)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (IntArray.full ( &( "arr" ) ) n ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) )
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (i < n) ”
  &&  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < (n - 1 )) ”
  &&  “ (0 < best) ”
  &&  “ (best <= m) ”
  &&  “ ((pos + 1 ) <= i) ”
  &&  “ (i <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (old_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (new_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (old_arrivals)) = n) ”
  &&  “ (((@Zlength Z) (new_arrivals)) = n) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) new_dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) new_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) new_arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) new_arrivals ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals ) ”
  &&  “ (BestBoostChoice n old_dist counts latest old_arrivals best pos ) ”
  &&  “ (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i ) ”
  &&  (((( &( "arr" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) 0))
  **  (IntArray.missing_i ( &( "arr" ) ) i 0 n ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) )
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_27 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (old_dist: (@list Z)) (old_arrivals: (@list Z)) (new_dist: (@list Z)) (new_arrivals: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (k_2: Z) (pos: Z) (best: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (0 <= pos)) (PreH6 : (pos < (n - 1 ))) (PreH7 : (0 < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1 ) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH16 : (((@Zlength Z) (times)) = m)) (PreH17 : (((@Zlength Z) (origins)) = m)) (PreH18 : (((@Zlength Z) (destinations)) = m)) (PreH19 : ((@Forall Z) (Z.le (0)) dist )) (PreH20 : ((@Forall Z) (Z.ge (100)) dist )) (PreH21 : ((@Forall Z) (Z.le (0)) times )) (PreH22 : ((@Forall Z) (Z.ge (100000)) times )) (PreH23 : ((@Forall Z) (Z.le (1)) origins )) (PreH24 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH25 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH26 : (((@Zlength Z) (old_dist)) = (n - 1 ))) (PreH27 : (((@Zlength Z) (new_dist)) = (n - 1 ))) (PreH28 : (((@Zlength Z) (old_arrivals)) = n)) (PreH29 : (((@Zlength Z) (new_arrivals)) = n)) (PreH30 : (((@Zlength Z) (latest)) = n)) (PreH31 : (((@Zlength Z) (counts)) = n)) (PreH32 : ((@Forall Z) (Z.le (0)) new_dist )) (PreH33 : ((@Forall Z) (Z.ge (100)) new_dist )) (PreH34 : ((@Forall Z) (Z.le (0)) latest )) (PreH35 : ((@Forall Z) (Z.ge (100000)) latest )) (PreH36 : ((@Forall Z) (Z.le (0)) counts )) (PreH37 : ((@Forall Z) (Z.ge (m)) counts )) (PreH38 : ((@Forall Z) (Z.le (0)) new_arrivals )) (PreH39 : ((@Forall Z) (Z.ge (200000)) new_arrivals )) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals )) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos )) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i )),
  (IntArray.full ( &( "arr" ) ) n ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) )
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (i < n) ”
  &&  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < (n - 1 )) ”
  &&  “ (0 < best) ”
  &&  “ (best <= m) ”
  &&  “ ((pos + 1 ) <= i) ”
  &&  “ (i <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (((@Zlength Z) (old_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (new_dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (old_arrivals)) = n) ”
  &&  “ (((@Zlength Z) (new_arrivals)) = n) ”
  &&  “ (((@Zlength Z) (latest)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) new_dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) new_dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) latest ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) latest ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts ) ”
  &&  “ ((@Forall Z) (Z.ge (m)) counts ) ”
  &&  “ ((@Forall Z) (Z.le (0)) new_arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) new_arrivals ) ”
  &&  “ (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals ) ”
  &&  “ (BestBoostChoice n old_dist counts latest old_arrivals best pos ) ”
  &&  “ (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i ) ”
  &&  (((( &( "late" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i latest 0))
  **  (IntArray.missing_i ( &( "late" ) ) i 0 n latest )
  **  (IntArray.full ( &( "arr" ) ) n ((@replace_Znth Z) (i) (((Znth i new_arrivals 0) - 1 )) (new_arrivals)) )
  **  (IntArray.full d (n - 1 ) new_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_28 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n) ”
  &&  “ (ans <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (ans >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (m >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < m) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= (i * 200000 )) ”
  &&  “ (ans <= 2000000000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals ) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.le (1)) destinations ) ”
  &&  “ (TravelSumPrefix m times destinations arrivals i ans ) ”
  &&  (((b + (i * sizeof(INT)))) # Int  |-> (Znth i destinations 0))
  **  (IntArray.missing_i b i 0 m destinations )
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_29 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full b m destinations )
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n) ”
  &&  “ (ans <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (ans >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (m >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < m) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= (i * 200000 )) ”
  &&  “ (ans <= 2000000000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals ) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.le (1)) destinations ) ”
  &&  “ (TravelSumPrefix m times destinations arrivals i ans ) ”
  &&  (((( &( "arr" ) ) + (((Znth i destinations 0) - 1 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth i destinations 0) - 1 ) arrivals 0))
  **  (IntArray.missing_i ( &( "arr" ) ) ((Znth i destinations 0) - 1 ) 0 n arrivals )
  **  (IntArray.full b m destinations )
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Definition solve_partial_solve_wit_30 :=
forall (dist: (@list Z)) (times: (@list Z)) (origins: (@list Z)) (destinations: (@list Z)) (n: Z) (m: Z) (k: Z) (d: Z) (t: Z) (a: Z) (b: Z) (final_dist: (@list Z)) (latest: (@list Z)) (counts: (@list Z)) (arrivals: (@list Z)) (k_2: Z) (i: Z) (ans: Z)  (PreH1 : (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 ))) (PreH2 : ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : (0 <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (0 <= ans)) (PreH18 : (ans <= (i * 200000 ))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Z) (dist)) = (n - 1 ))) (PreH25 : (((@Zlength Z) (times)) = m)) (PreH26 : (((@Zlength Z) (origins)) = m)) (PreH27 : (((@Zlength Z) (destinations)) = m)) (PreH28 : ((@Forall Z) (Z.le (0)) dist )) (PreH29 : ((@Forall Z) (Z.ge (100)) dist )) (PreH30 : ((@Forall Z) (Z.le (0)) times )) (PreH31 : ((@Forall Z) (Z.ge (100000)) times )) (PreH32 : ((@Forall Z) (Z.le (1)) origins )) (PreH33 : ((@Forall Z) (Z.ge (n)) destinations )) (PreH34 : ((@Forall2 Z Z) Z.lt origins destinations )) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals )) (PreH36 : (((@Zlength Z) (arrivals)) = n)) (PreH37 : ((@Forall Z) (Z.le (0)) arrivals )) (PreH38 : ((@Forall Z) (Z.ge (200000)) arrivals )) (PreH39 : ((@Forall Z) (Z.le (1)) destinations )) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans )),
  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full b m destinations )
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
|--
  “ (0 <= (((@Znth Z) (i) (destinations) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) (i) (destinations) (0)) - 1 ) < n) ”
  &&  “ (ans <= INT_MAX) ”
  &&  “ (k_2 <= INT_MAX) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (ans >= INT_MIN) ”
  &&  “ (k_2 >= INT_MIN) ”
  &&  “ (m >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i < m) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= (i * 200000 )) ”
  &&  “ (ans <= 2000000000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  “ (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals ) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.ge (200000)) arrivals ) ”
  &&  “ ((@Forall Z) (Z.le (1)) destinations ) ”
  &&  “ (TravelSumPrefix m times destinations arrivals i ans ) ”
  &&  (((t + (i * sizeof(INT)))) # Int  |-> (Znth i times 0))
  **  (IntArray.missing_i t i 0 m times )
  **  (IntArray.full ( &( "arr" ) ) n arrivals )
  **  (IntArray.full b m destinations )
  **  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full a m origins )
  **  (IntArray.full ( &( "late" ) ) n latest )
  **  (IntArray.undef_seg ( &( "late" ) ) n 1000 )
  **  (IntArray.full ( &( "off" ) ) n counts )
  **  (IntArray.undef_seg ( &( "off" ) ) n 1000 )
  **  (IntArray.undef_seg ( &( "arr" ) ) n 1000 )
.

Module Type VC_Correct.


Axiom proof_of_solve_safety_wit_1 : solve_safety_wit_1.
Axiom proof_of_solve_safety_wit_2 : solve_safety_wit_2.
Axiom proof_of_solve_safety_wit_3 : solve_safety_wit_3.
Axiom proof_of_solve_safety_wit_4 : solve_safety_wit_4.
Axiom proof_of_solve_safety_wit_5 : solve_safety_wit_5.
Axiom proof_of_solve_safety_wit_6 : solve_safety_wit_6.
Axiom proof_of_solve_safety_wit_7 : solve_safety_wit_7.
Axiom proof_of_solve_safety_wit_8 : solve_safety_wit_8.
Axiom proof_of_solve_safety_wit_9 : solve_safety_wit_9.
Axiom proof_of_solve_safety_wit_10 : solve_safety_wit_10.
Axiom proof_of_solve_safety_wit_11 : solve_safety_wit_11.
Axiom proof_of_solve_safety_wit_12 : solve_safety_wit_12.
Axiom proof_of_solve_safety_wit_13 : solve_safety_wit_13.
Axiom proof_of_solve_safety_wit_14 : solve_safety_wit_14.
Axiom proof_of_solve_safety_wit_15 : solve_safety_wit_15.
Axiom proof_of_solve_safety_wit_16 : solve_safety_wit_16.
Axiom proof_of_solve_safety_wit_17 : solve_safety_wit_17.
Axiom proof_of_solve_safety_wit_18 : solve_safety_wit_18.
Axiom proof_of_solve_safety_wit_19 : solve_safety_wit_19.
Axiom proof_of_solve_safety_wit_20 : solve_safety_wit_20.
Axiom proof_of_solve_safety_wit_21 : solve_safety_wit_21.
Axiom proof_of_solve_safety_wit_22 : solve_safety_wit_22.
Axiom proof_of_solve_safety_wit_23 : solve_safety_wit_23.
Axiom proof_of_solve_safety_wit_24 : solve_safety_wit_24.
Axiom proof_of_solve_safety_wit_25 : solve_safety_wit_25.
Axiom proof_of_solve_safety_wit_26 : solve_safety_wit_26.
Axiom proof_of_solve_safety_wit_27 : solve_safety_wit_27.
Axiom proof_of_solve_safety_wit_28 : solve_safety_wit_28.
Axiom proof_of_solve_safety_wit_29 : solve_safety_wit_29.
Axiom proof_of_solve_safety_wit_30 : solve_safety_wit_30.
Axiom proof_of_solve_safety_wit_31 : solve_safety_wit_31.
Axiom proof_of_solve_safety_wit_32 : solve_safety_wit_32.
Axiom proof_of_solve_safety_wit_33 : solve_safety_wit_33.
Axiom proof_of_solve_safety_wit_34 : solve_safety_wit_34.
Axiom proof_of_solve_safety_wit_35 : solve_safety_wit_35.
Axiom proof_of_solve_safety_wit_36 : solve_safety_wit_36.
Axiom proof_of_solve_safety_wit_37 : solve_safety_wit_37.
Axiom proof_of_solve_safety_wit_38 : solve_safety_wit_38.
Axiom proof_of_solve_safety_wit_39 : solve_safety_wit_39.
Axiom proof_of_solve_safety_wit_40 : solve_safety_wit_40.
Axiom proof_of_solve_safety_wit_41 : solve_safety_wit_41.
Axiom proof_of_solve_safety_wit_42 : solve_safety_wit_42.
Axiom proof_of_solve_safety_wit_43 : solve_safety_wit_43.
Axiom proof_of_solve_safety_wit_44 : solve_safety_wit_44.
Axiom proof_of_solve_safety_wit_45 : solve_safety_wit_45.
Axiom proof_of_solve_safety_wit_46 : solve_safety_wit_46.
Axiom proof_of_solve_safety_wit_47 : solve_safety_wit_47.
Axiom proof_of_solve_safety_wit_48 : solve_safety_wit_48.
Axiom proof_of_solve_safety_wit_49 : solve_safety_wit_49.
Axiom proof_of_solve_safety_wit_50 : solve_safety_wit_50.
Axiom proof_of_solve_safety_wit_51 : solve_safety_wit_51.
Axiom proof_of_solve_safety_wit_52 : solve_safety_wit_52.
Axiom proof_of_solve_safety_wit_53 : solve_safety_wit_53.
Axiom proof_of_solve_safety_wit_54 : solve_safety_wit_54.
Axiom proof_of_solve_safety_wit_55 : solve_safety_wit_55.
Axiom proof_of_solve_safety_wit_56 : solve_safety_wit_56.
Axiom proof_of_solve_safety_wit_57 : solve_safety_wit_57.
Axiom proof_of_solve_safety_wit_58 : solve_safety_wit_58.
Axiom proof_of_solve_safety_wit_59 : solve_safety_wit_59.
Axiom proof_of_solve_safety_wit_60 : solve_safety_wit_60.
Axiom proof_of_solve_safety_wit_61 : solve_safety_wit_61.
Axiom proof_of_solve_safety_wit_62 : solve_safety_wit_62.
Axiom proof_of_solve_safety_wit_63 : solve_safety_wit_63.
Axiom proof_of_solve_safety_wit_64 : solve_safety_wit_64.
Axiom proof_of_solve_safety_wit_65 : solve_safety_wit_65.
Axiom proof_of_solve_safety_wit_66 : solve_safety_wit_66.
Axiom proof_of_solve_safety_wit_67 : solve_safety_wit_67.
Axiom proof_of_solve_safety_wit_68 : solve_safety_wit_68.
Axiom proof_of_solve_safety_wit_69 : solve_safety_wit_69.
Axiom proof_of_solve_safety_wit_70 : solve_safety_wit_70.
Axiom proof_of_solve_safety_wit_71 : solve_safety_wit_71.
Axiom proof_of_solve_safety_wit_72 : solve_safety_wit_72.
Axiom proof_of_solve_safety_wit_73 : solve_safety_wit_73.
Axiom proof_of_solve_safety_wit_74 : solve_safety_wit_74.
Axiom proof_of_solve_safety_wit_75 : solve_safety_wit_75.
Axiom proof_of_solve_safety_wit_76 : solve_safety_wit_76.
Axiom proof_of_solve_safety_wit_77 : solve_safety_wit_77.
Axiom proof_of_solve_safety_wit_78 : solve_safety_wit_78.
Axiom proof_of_solve_safety_wit_79 : solve_safety_wit_79.
Axiom proof_of_solve_safety_wit_80 : solve_safety_wit_80.
Axiom proof_of_solve_entail_wit_1 : solve_entail_wit_1.
Axiom proof_of_solve_entail_wit_2 : solve_entail_wit_2.
Axiom proof_of_solve_entail_wit_3 : solve_entail_wit_3.
Axiom proof_of_solve_entail_wit_4 : solve_entail_wit_4.
Axiom proof_of_solve_entail_wit_5_1 : solve_entail_wit_5_1.
Axiom proof_of_solve_entail_wit_5_2 : solve_entail_wit_5_2.
Axiom proof_of_solve_entail_wit_6 : solve_entail_wit_6.
Axiom proof_of_solve_entail_wit_7_1 : solve_entail_wit_7_1.
Axiom proof_of_solve_entail_wit_7_2 : solve_entail_wit_7_2.
Axiom proof_of_solve_entail_wit_7_3 : solve_entail_wit_7_3.
Axiom proof_of_solve_entail_wit_7_4 : solve_entail_wit_7_4.
Axiom proof_of_solve_entail_wit_8 : solve_entail_wit_8.
Axiom proof_of_solve_entail_wit_9 : solve_entail_wit_9.
Axiom proof_of_solve_entail_wit_10 : solve_entail_wit_10.
Axiom proof_of_solve_entail_wit_11 : solve_entail_wit_11.
Axiom proof_of_solve_entail_wit_12_1 : solve_entail_wit_12_1.
Axiom proof_of_solve_entail_wit_12_2 : solve_entail_wit_12_2.
Axiom proof_of_solve_entail_wit_13_1 : solve_entail_wit_13_1.
Axiom proof_of_solve_entail_wit_13_2 : solve_entail_wit_13_2.
Axiom proof_of_solve_entail_wit_13_3 : solve_entail_wit_13_3.
Axiom proof_of_solve_entail_wit_14 : solve_entail_wit_14.
Axiom proof_of_solve_entail_wit_15 : solve_entail_wit_15.
Axiom proof_of_solve_entail_wit_16_1 : solve_entail_wit_16_1.
Axiom proof_of_solve_entail_wit_16_2 : solve_entail_wit_16_2.
Axiom proof_of_solve_entail_wit_17_1 : solve_entail_wit_17_1.
Axiom proof_of_solve_entail_wit_17_2 : solve_entail_wit_17_2.
Axiom proof_of_solve_entail_wit_17_3 : solve_entail_wit_17_3.
Axiom proof_of_solve_entail_wit_18 : solve_entail_wit_18.
Axiom proof_of_solve_entail_wit_19 : solve_entail_wit_19.
Axiom proof_of_solve_entail_wit_20 : solve_entail_wit_20.
Axiom proof_of_solve_return_wit_1 : solve_return_wit_1.
Axiom proof_of_solve_partial_solve_wit_1 : solve_partial_solve_wit_1.
Axiom proof_of_solve_partial_solve_wit_2 : solve_partial_solve_wit_2.
Axiom proof_of_solve_partial_solve_wit_3 : solve_partial_solve_wit_3.
Axiom proof_of_solve_partial_solve_wit_4 : solve_partial_solve_wit_4.
Axiom proof_of_solve_partial_solve_wit_5 : solve_partial_solve_wit_5.
Axiom proof_of_solve_partial_solve_wit_6 : solve_partial_solve_wit_6.
Axiom proof_of_solve_partial_solve_wit_7 : solve_partial_solve_wit_7.
Axiom proof_of_solve_partial_solve_wit_8 : solve_partial_solve_wit_8.
Axiom proof_of_solve_partial_solve_wit_9 : solve_partial_solve_wit_9.
Axiom proof_of_solve_partial_solve_wit_10 : solve_partial_solve_wit_10.
Axiom proof_of_solve_partial_solve_wit_11 : solve_partial_solve_wit_11.
Axiom proof_of_solve_partial_solve_wit_12 : solve_partial_solve_wit_12.
Axiom proof_of_solve_partial_solve_wit_13 : solve_partial_solve_wit_13.
Axiom proof_of_solve_partial_solve_wit_14 : solve_partial_solve_wit_14.
Axiom proof_of_solve_partial_solve_wit_15 : solve_partial_solve_wit_15.
Axiom proof_of_solve_partial_solve_wit_16 : solve_partial_solve_wit_16.
Axiom proof_of_solve_partial_solve_wit_17 : solve_partial_solve_wit_17.
Axiom proof_of_solve_partial_solve_wit_18 : solve_partial_solve_wit_18.
Axiom proof_of_solve_partial_solve_wit_19 : solve_partial_solve_wit_19.
Axiom proof_of_solve_partial_solve_wit_20 : solve_partial_solve_wit_20.
Axiom proof_of_solve_partial_solve_wit_21 : solve_partial_solve_wit_21.
Axiom proof_of_solve_partial_solve_wit_22 : solve_partial_solve_wit_22.
Axiom proof_of_solve_partial_solve_wit_23 : solve_partial_solve_wit_23.
Axiom proof_of_solve_partial_solve_wit_24 : solve_partial_solve_wit_24.
Axiom proof_of_solve_partial_solve_wit_25 : solve_partial_solve_wit_25.
Axiom proof_of_solve_partial_solve_wit_26 : solve_partial_solve_wit_26.
Axiom proof_of_solve_partial_solve_wit_27 : solve_partial_solve_wit_27.
Axiom proof_of_solve_partial_solve_wit_28 : solve_partial_solve_wit_28.
Axiom proof_of_solve_partial_solve_wit_29 : solve_partial_solve_wit_29.
Axiom proof_of_solve_partial_solve_wit_30 : solve_partial_solve_wit_30.

End VC_Correct.
