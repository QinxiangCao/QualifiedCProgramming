From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.magic_items.magic_items_lib.
Local Open Scope sac.

Module Specs.
Module magic_items.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (al: (@list Z)),
ALL (bl: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as c), ((_ as a), (_ as b)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )))
  (fun '((_ as n), ((_ as c), ((_ as a), (_ as b)))) retval =>
  (“ (MaximumMagicRevenue c al bl retval ) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )))
  F.
End magic_items.
End Specs.

Module FnPtrSpec.
Module magic_items.
Definition default : Assertion :=
  func_ptr_spec ( &( "magic_items" ) ) Specs.magic_items.default.
End magic_items.
End FnPtrSpec.

(*----- Function magic_items -----*)

Definition magic_items_safety_wit_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= c)) (PreH4 : (c <= 5000)) (PreH5 : ((@Forall Z) (Z.le (1)) al )) (PreH6 : ((@Forall2 Z Z) Z.le al bl )) (PreH7 : ((@Forall Z) (Z.ge (10000)) bl )),
  ((( &( "s" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_items_safety_wit_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= c)) (PreH4 : (c <= 5000)) (PreH5 : ((@Forall Z) (Z.le (1)) al )) (PreH6 : ((@Forall2 Z Z) Z.le al bl )) (PreH7 : ((@Forall Z) (Z.ge (10000)) bl )),
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_items_safety_wit_3 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= c)) (PreH4 : (c <= 5000)) (PreH5 : ((@Forall Z) (Z.le (1)) al )) (PreH6 : ((@Forall2 Z Z) Z.le al bl )) (PreH7 : ((@Forall Z) (Z.ge (10000)) bl )),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_items_safety_wit_4 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= c)) (PreH4 : (c <= 5000)) (PreH5 : ((@Forall Z) (Z.le (1)) al )) (PreH6 : ((@Forall2 Z Z) Z.le al bl )) (PreH7 : ((@Forall Z) (Z.ge (10000)) bl )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_items_safety_wit_5 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i bl 0) - (Znth i al 0) ) - c )) ”
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i bl 0) - (Znth i al 0) ) - c )) ”
).

Definition magic_items_safety_wit_5_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= INT_MAX) ”
.

Definition magic_items_safety_wit_5_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((INT_MIN) <= (((Znth i bl 0) - (Znth i al 0) ) - c )) ”
.

Definition magic_items_safety_wit_6 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (((Znth i bl 0) - (Znth i al 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i bl 0) - (Znth i al 0) )) ”
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (((Znth i bl 0) - (Znth i al 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i bl 0) - (Znth i al 0) )) ”
).

Definition magic_items_safety_wit_6_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (((Znth i bl 0) - (Znth i al 0) ) <= INT_MAX) ”
.

Definition magic_items_safety_wit_6_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((INT_MIN) <= ((Znth i bl 0) - (Znth i al 0) )) ”
.

Definition magic_items_safety_wit_7 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((t + (Znth i al 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + (Znth i al 0) )) ”
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((t + (Znth i al 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + (Znth i al 0) )) ”
).

Definition magic_items_safety_wit_7_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((t + (Znth i al 0) ) <= INT_MAX) ”
.

Definition magic_items_safety_wit_7_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((INT_MIN) <= (t + (Znth i al 0) )) ”
.

Definition magic_items_safety_wit_8 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((ans + (Znth i al 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ans + (Znth i al 0) )) ”
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((ans + (Znth i al 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ans + (Znth i al 0) )) ”
).

Definition magic_items_safety_wit_8_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((ans + (Znth i al 0) ) <= INT_MAX) ”
.

Definition magic_items_safety_wit_8_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((INT_MIN) <= (ans + (Znth i al 0) )) ”
.

Definition magic_items_safety_wit_9 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> (ans + (Znth i al 0) ))
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_items_safety_wit_10 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> (ans + (Znth i al 0) ))
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) )) ”
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> (ans + (Znth i al 0) ))
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) )) ”
).

Definition magic_items_safety_wit_10_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> (ans + (Znth i al 0) ))
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) ) <= INT_MAX) ”
.

Definition magic_items_safety_wit_10_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> (ans + (Znth i al 0) ))
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((INT_MIN) <= ((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) )) ”
.

Definition magic_items_safety_wit_11 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> (ans + (Znth i al 0) ))
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((s + (Znth i al 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + (Znth i al 0) )) ”
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> (ans + (Znth i al 0) ))
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((s + (Znth i al 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + (Znth i al 0) )) ”
).

Definition magic_items_safety_wit_11_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> (ans + (Znth i al 0) ))
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((s + (Znth i al 0) ) <= INT_MAX) ”
.

Definition magic_items_safety_wit_11_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> (ans + (Znth i al 0) ))
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((INT_MIN) <= (s + (Znth i al 0) )) ”
.

Definition magic_items_safety_wit_12 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) ))
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition magic_items_safety_wit_13 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) ))
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_items_safety_wit_14 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> (s + (Znth i al 0) ))
  **  ((( &( "ans" ) )) # Int  |-> (ans + (Znth i al 0) ))
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition magic_items_safety_wit_15 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (t + (Znth i al 0) ))
  **  ((( &( "s" ) )) # Int  |-> (s + (Znth i al 0) ))
  **  ((( &( "ans" ) )) # Int  |-> (ans + (Znth i al 0) ))
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_items_safety_wit_16 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (s < c)) (PreH2 : (t >= c)) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (1)) al )) (PreH11 : ((@Forall2 Z Z) Z.le al bl )) (PreH12 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH13 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH14 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH16 : (0 <= t)) (PreH17 : (t <= (10000 * i ))) (PreH18 : (0 <= s)) (PreH19 : (s <= (10000 * i ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= (10000 * i ))),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((c - s ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c - s )) ”
.

Definition magic_items_safety_wit_17 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (s < c)) (PreH2 : (t >= c)) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (1)) al )) (PreH11 : ((@Forall2 Z Z) Z.le al bl )) (PreH12 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH13 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH14 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH16 : (0 <= t)) (PreH17 : (t <= (10000 * i ))) (PreH18 : (0 <= s)) (PreH19 : (s <= (10000 * i ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= (10000 * i ))),
  ((( &( "k" ) )) # Int  |-> (c - s ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_items_safety_wit_18 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (s < c)) (PreH2 : (t >= c)) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (1)) al )) (PreH11 : ((@Forall2 Z Z) Z.le al bl )) (PreH12 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH13 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH14 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH16 : (0 <= t)) (PreH17 : (t <= (10000 * i ))) (PreH18 : (0 <= s)) (PreH19 : (s <= (10000 * i ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= (10000 * i ))),
  ((( &( "k" ) )) # Int  |-> (c - s ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_items_safety_wit_19 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (s < c)) (PreH2 : (t >= c)) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (1)) al )) (PreH11 : ((@Forall2 Z Z) Z.le al bl )) (PreH12 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH13 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH14 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH16 : (0 <= t)) (PreH17 : (t <= (10000 * i ))) (PreH18 : (0 <= s)) (PreH19 : (s <= (10000 * i ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= (10000 * i ))),
  ((( &( "j" ) )) # Int  |->_)
  **  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "dp" ) ) 1 5001 )
  **  ((( &( "k" ) )) # Int  |-> (c - s ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_items_safety_wit_20 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (j: Z) (ans: Z)  (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (1 <= j)) (PreH9 : (j <= (k + 1 ))) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : (((@Znth Z) (0) (dl) (0)) = 0)) (PreH19 : ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (j) (dl)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.seg ( &( "dp" ) ) 0 j dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) j 5001 )
|--
  “ (10000001 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10000001) ”
.

Definition magic_items_safety_wit_21 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (j: Z) (ans: Z)  (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (1 <= j)) (PreH9 : (j <= (k + 1 ))) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : (((@Znth Z) (0) (dl) (0)) = 0)) (PreH19 : ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (j) (dl)) )),
  (IntArray.seg ( &( "dp" ) ) 0 (j + 1 ) ((@app Z) (dl) (((@cons Z) (10000001) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (j + 1 ) 5001 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition magic_items_safety_wit_22 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (j: Z) (ans: Z)  (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (1 <= j)) (PreH9 : (j <= (k + 1 ))) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : (((@Znth Z) (0) (dl) (0)) = 0)) (PreH19 : ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (j) (dl)) )),
  (IntArray.seg ( &( "dp" ) ) 0 (j + 1 ) ((@app Z) (dl) (((@cons Z) (10000001) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (j + 1 ) 5001 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_items_safety_wit_23 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (j: Z) (ans: Z)  (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (1 <= j)) (PreH9 : (j <= (k + 1 ))) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : (((@Znth Z) (0) (dl) (0)) = 0)) (PreH19 : ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (j) (dl)) )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.seg ( &( "dp" ) ) 0 j dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) j 5001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_items_safety_wit_24 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i bl 0) - (Znth i al 0) ) - c )) ”
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i bl 0) - (Znth i al 0) ) - c )) ”
).

Definition magic_items_safety_wit_24_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= INT_MAX) ”
.

Definition magic_items_safety_wit_24_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((INT_MIN) <= (((Znth i bl 0) - (Znth i al 0) ) - c )) ”
.

Definition magic_items_safety_wit_25 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (((Znth i bl 0) - (Znth i al 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i bl 0) - (Znth i al 0) )) ”
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (((Znth i bl 0) - (Znth i al 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i bl 0) - (Znth i al 0) )) ”
).

Definition magic_items_safety_wit_25_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (((Znth i bl 0) - (Znth i al 0) ) <= INT_MAX) ”
.

Definition magic_items_safety_wit_25_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((INT_MIN) <= ((Znth i bl 0) - (Znth i al 0) )) ”
.

Definition magic_items_safety_wit_26 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "d" ) )) # Int  |-> (((Znth i bl 0) - (Znth i al 0) ) - c ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_items_safety_wit_27 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= c)) (PreH4 : (c <= 5000)) (PreH5 : (1 <= k)) (PreH6 : (k <= c)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j <= k)) (PreH11 : (1 <= (Znth i al 0))) (PreH12 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH13 : (0 < d)) (PreH14 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH15 : (c <= (ListLib.sum (al)))) (PreH16 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH17 : (0 <= ans)) (PreH18 : (ans <= 10000000)) (PreH19 : ((@Forall Z) (Z.le (1)) al )) (PreH20 : ((@Forall2 Z Z) Z.le al bl )) (PreH21 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH22 : ((@Forall Z) (Z.le (0)) dl )) (PreH23 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH24 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH25 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_items_safety_wit_28 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= k)) (PreH12 : (1 <= (Znth i al 0))) (PreH13 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH14 : (0 < d)) (PreH15 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH16 : (c <= (ListLib.sum (al)))) (PreH17 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= 10000000)) (PreH20 : ((@Forall Z) (Z.le (1)) al )) (PreH21 : ((@Forall2 Z Z) Z.le al bl )) (PreH22 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH23 : ((@Forall Z) (Z.le (0)) dl )) (PreH24 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH26 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((j - (Znth i al 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - (Znth i al 0) )) ”
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= k)) (PreH12 : (1 <= (Znth i al 0))) (PreH13 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH14 : (0 < d)) (PreH15 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH16 : (c <= (ListLib.sum (al)))) (PreH17 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= 10000000)) (PreH20 : ((@Forall Z) (Z.le (1)) al )) (PreH21 : ((@Forall2 Z Z) Z.le al bl )) (PreH22 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH23 : ((@Forall Z) (Z.le (0)) dl )) (PreH24 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH26 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((j - (Znth i al 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - (Znth i al 0) )) ”
).

Definition magic_items_safety_wit_28_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= k)) (PreH12 : (1 <= (Znth i al 0))) (PreH13 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH14 : (0 < d)) (PreH15 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH16 : (c <= (ListLib.sum (al)))) (PreH17 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= 10000000)) (PreH20 : ((@Forall Z) (Z.le (1)) al )) (PreH21 : ((@Forall2 Z Z) Z.le al bl )) (PreH22 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH23 : ((@Forall Z) (Z.le (0)) dl )) (PreH24 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH26 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((j - (Znth i al 0) ) <= INT_MAX) ”
.

Definition magic_items_safety_wit_28_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= k)) (PreH12 : (1 <= (Znth i al 0))) (PreH13 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH14 : (0 < d)) (PreH15 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH16 : (c <= (ListLib.sum (al)))) (PreH17 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= 10000000)) (PreH20 : ((@Forall Z) (Z.le (1)) al )) (PreH21 : ((@Forall2 Z Z) Z.le al bl )) (PreH22 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH23 : ((@Forall Z) (Z.le (0)) dl )) (PreH24 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH26 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((INT_MIN) <= (j - (Znth i al 0) )) ”
.

Definition magic_items_safety_wit_29 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= k)) (PreH12 : (1 <= (Znth i al 0))) (PreH13 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH14 : (0 < d)) (PreH15 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH16 : (c <= (ListLib.sum (al)))) (PreH17 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= 10000000)) (PreH20 : ((@Forall Z) (Z.le (1)) al )) (PreH21 : ((@Forall2 Z Z) Z.le al bl )) (PreH22 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH23 : ((@Forall Z) (Z.le (0)) dl )) (PreH24 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH26 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  ((( &( "r" ) )) # Int  |-> (j - (Znth i al 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_items_safety_wit_30 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : ((j - (Znth i al 0) ) < 0)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= k)) (PreH13 : (1 <= (Znth i al 0))) (PreH14 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH15 : (0 < d)) (PreH16 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH17 : (c <= (ListLib.sum (al)))) (PreH18 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= 10000000)) (PreH21 : ((@Forall Z) (Z.le (1)) al )) (PreH22 : ((@Forall2 Z Z) Z.le al bl )) (PreH23 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH24 : ((@Forall Z) (Z.le (0)) dl )) (PreH25 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH27 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  ((( &( "r" ) )) # Int  |-> (j - (Znth i al 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_items_safety_wit_31 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : ((j - (Znth i al 0) ) < 0)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= k)) (PreH13 : (1 <= (Znth i al 0))) (PreH14 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH15 : (0 < d)) (PreH16 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH17 : (c <= (ListLib.sum (al)))) (PreH18 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= 10000000)) (PreH21 : ((@Forall Z) (Z.le (1)) al )) (PreH22 : ((@Forall2 Z Z) Z.le al bl )) (PreH23 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH24 : ((@Forall Z) (Z.le (0)) dl )) (PreH25 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH27 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  ((( &( "v" ) )) # Int  |->_)
  **  (IntArray.full a n al )
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (((Znth 0 dl 0) + d ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 0 dl 0) + d )) ”
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : ((j - (Znth i al 0) ) < 0)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= k)) (PreH13 : (1 <= (Znth i al 0))) (PreH14 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH15 : (0 < d)) (PreH16 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH17 : (c <= (ListLib.sum (al)))) (PreH18 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= 10000000)) (PreH21 : ((@Forall Z) (Z.le (1)) al )) (PreH22 : ((@Forall2 Z Z) Z.le al bl )) (PreH23 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH24 : ((@Forall Z) (Z.le (0)) dl )) (PreH25 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH27 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  ((( &( "v" ) )) # Int  |->_)
  **  (IntArray.full a n al )
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (((Znth 0 dl 0) + d ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 0 dl 0) + d )) ”
).

Definition magic_items_safety_wit_31_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : ((j - (Znth i al 0) ) < 0)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= k)) (PreH13 : (1 <= (Znth i al 0))) (PreH14 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH15 : (0 < d)) (PreH16 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH17 : (c <= (ListLib.sum (al)))) (PreH18 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= 10000000)) (PreH21 : ((@Forall Z) (Z.le (1)) al )) (PreH22 : ((@Forall2 Z Z) Z.le al bl )) (PreH23 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH24 : ((@Forall Z) (Z.le (0)) dl )) (PreH25 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH27 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  ((( &( "v" ) )) # Int  |->_)
  **  (IntArray.full a n al )
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (((Znth 0 dl 0) + d ) <= INT_MAX) ”
.

Definition magic_items_safety_wit_31_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : ((j - (Znth i al 0) ) < 0)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= k)) (PreH13 : (1 <= (Znth i al 0))) (PreH14 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH15 : (0 < d)) (PreH16 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH17 : (c <= (ListLib.sum (al)))) (PreH18 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= 10000000)) (PreH21 : ((@Forall Z) (Z.le (1)) al )) (PreH22 : ((@Forall2 Z Z) Z.le al bl )) (PreH23 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH24 : ((@Forall Z) (Z.le (0)) dl )) (PreH25 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH27 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  ((( &( "v" ) )) # Int  |->_)
  **  (IntArray.full a n al )
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((INT_MIN) <= ((Znth 0 dl 0) + d )) ”
.

Definition magic_items_safety_wit_32 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : ((j - (Znth i al 0) ) >= 0)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= k)) (PreH13 : (1 <= (Znth i al 0))) (PreH14 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH15 : (0 < d)) (PreH16 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH17 : (c <= (ListLib.sum (al)))) (PreH18 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= 10000000)) (PreH21 : ((@Forall Z) (Z.le (1)) al )) (PreH22 : ((@Forall2 Z Z) Z.le al bl )) (PreH23 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH24 : ((@Forall Z) (Z.le (0)) dl )) (PreH25 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH27 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  ((( &( "v" ) )) # Int  |->_)
  **  (IntArray.full a n al )
  **  ((( &( "r" ) )) # Int  |-> (j - (Znth i al 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (((Znth (j - (Znth i al 0) ) dl 0) + d ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (j - (Znth i al 0) ) dl 0) + d )) ”
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : ((j - (Znth i al 0) ) >= 0)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= k)) (PreH13 : (1 <= (Znth i al 0))) (PreH14 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH15 : (0 < d)) (PreH16 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH17 : (c <= (ListLib.sum (al)))) (PreH18 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= 10000000)) (PreH21 : ((@Forall Z) (Z.le (1)) al )) (PreH22 : ((@Forall2 Z Z) Z.le al bl )) (PreH23 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH24 : ((@Forall Z) (Z.le (0)) dl )) (PreH25 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH27 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  ((( &( "v" ) )) # Int  |->_)
  **  (IntArray.full a n al )
  **  ((( &( "r" ) )) # Int  |-> (j - (Znth i al 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (((Znth (j - (Znth i al 0) ) dl 0) + d ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (j - (Znth i al 0) ) dl 0) + d )) ”
).

Definition magic_items_safety_wit_32_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : ((j - (Znth i al 0) ) >= 0)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= k)) (PreH13 : (1 <= (Znth i al 0))) (PreH14 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH15 : (0 < d)) (PreH16 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH17 : (c <= (ListLib.sum (al)))) (PreH18 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= 10000000)) (PreH21 : ((@Forall Z) (Z.le (1)) al )) (PreH22 : ((@Forall2 Z Z) Z.le al bl )) (PreH23 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH24 : ((@Forall Z) (Z.le (0)) dl )) (PreH25 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH27 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  ((( &( "v" ) )) # Int  |->_)
  **  (IntArray.full a n al )
  **  ((( &( "r" ) )) # Int  |-> (j - (Znth i al 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (((Znth (j - (Znth i al 0) ) dl 0) + d ) <= INT_MAX) ”
.

Definition magic_items_safety_wit_32_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : ((j - (Znth i al 0) ) >= 0)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= k)) (PreH13 : (1 <= (Znth i al 0))) (PreH14 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH15 : (0 < d)) (PreH16 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH17 : (c <= (ListLib.sum (al)))) (PreH18 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= 10000000)) (PreH21 : ((@Forall Z) (Z.le (1)) al )) (PreH22 : ((@Forall2 Z Z) Z.le al bl )) (PreH23 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH24 : ((@Forall Z) (Z.le (0)) dl )) (PreH25 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH27 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  ((( &( "v" ) )) # Int  |->_)
  **  (IntArray.full a n al )
  **  ((( &( "r" ) )) # Int  |-> (j - (Znth i al 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((INT_MIN) <= ((Znth (j - (Znth i al 0) ) dl 0) + d )) ”
.

Definition magic_items_safety_wit_33 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth 0 dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) < 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) ((@replace_Znth Z) (j) (((Znth 0 dl 0) + d )) (dl)) )
  **  (IntArray.full a n al )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition magic_items_safety_wit_34 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth 0 dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) < 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) ((@replace_Znth Z) (j) (((Znth 0 dl 0) + d )) (dl)) )
  **  (IntArray.full a n al )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_items_safety_wit_35 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth (j - (Znth i al 0) ) dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) >= 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) ((@replace_Znth Z) (j) (((Znth (j - (Znth i al 0) ) dl 0) + d )) (dl)) )
  **  (IntArray.full a n al )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition magic_items_safety_wit_36 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth (j - (Znth i al 0) ) dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) >= 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) ((@replace_Znth Z) (j) (((Znth (j - (Znth i al 0) ) dl 0) + d )) (dl)) )
  **  (IntArray.full a n al )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_items_safety_wit_37 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth 0 dl 0) + d ) >= (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) < 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition magic_items_safety_wit_38 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth 0 dl 0) + d ) >= (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) < 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_items_safety_wit_39 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth (j - (Znth i al 0) ) dl 0) + d ) >= (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) >= 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition magic_items_safety_wit_40 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth (j - (Znth i al 0) ) dl 0) + d ) >= (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) >= 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_items_safety_wit_41 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= k)) (PreH12 : (1 <= (Znth i al 0))) (PreH13 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH14 : (0 < d)) (PreH15 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH16 : (c <= (ListLib.sum (al)))) (PreH17 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= 10000000)) (PreH20 : ((@Forall Z) (Z.le (1)) al )) (PreH21 : ((@Forall2 Z Z) Z.le al bl )) (PreH22 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH23 : ((@Forall Z) (Z.le (0)) dl )) (PreH24 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH26 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition magic_items_safety_wit_42 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= k)) (PreH12 : (1 <= (Znth i al 0))) (PreH13 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH14 : (0 < d)) (PreH15 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH16 : (c <= (ListLib.sum (al)))) (PreH17 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= 10000000)) (PreH20 : ((@Forall Z) (Z.le (1)) al )) (PreH21 : ((@Forall2 Z Z) Z.le al bl )) (PreH22 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH23 : ((@Forall Z) (Z.le (0)) dl )) (PreH24 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH26 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_items_safety_wit_43 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH12 : (c <= (ListLib.sum (al)))) (PreH13 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= 10000000)) (PreH16 : ((@Forall Z) (Z.le (1)) al )) (PreH17 : ((@Forall2 Z Z) Z.le al bl )) (PreH18 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH19 : ((@Forall Z) (Z.le (0)) dl )) (PreH20 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition magic_items_safety_wit_44 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH12 : (c <= (ListLib.sum (al)))) (PreH13 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= 10000000)) (PreH16 : ((@Forall Z) (Z.le (1)) al )) (PreH17 : ((@Forall2 Z Z) Z.le al bl )) (PreH18 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH19 : ((@Forall Z) (Z.le (0)) dl )) (PreH20 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_items_safety_wit_45 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((ans - (Znth k dl 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ans - (Znth k dl 0) )) ”
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((ans - (Znth k dl 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ans - (Znth k dl 0) )) ”
).

Definition magic_items_safety_wit_45_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((ans - (Znth k dl 0) ) <= INT_MAX) ”
.

Definition magic_items_safety_wit_45_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((INT_MIN) <= (ans - (Znth k dl 0) )) ”
.

Definition magic_items_entail_wit_1 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= c)) (PreH4 : (c <= 5000)) (PreH5 : ((@Forall Z) (Z.le (1)) al )) (PreH6 : ((@Forall2 Z Z) Z.le al bl )) (PreH7 : ((@Forall Z) (Z.ge (10000)) bl )),
  (IntArray.undef_full ( &( "dp" ) ) 5001 )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ (0 = (ListLib.sum (((@sublist Z) (0) (0) (al))))) ”
  &&  “ (0 = (FreeCash (c) (((@sublist Z) (0) (0) (al))) (((@sublist Z) (0) (0) (bl))))) ”
  &&  “ (0 = (UnconstrainedRevenue (c) (((@sublist Z) (0) (0) (al))) (((@sublist Z) (0) (0) (bl))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (10000 * 0 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (10000 * 0 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (10000 * 0 )) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= c)) (PreH4 : (c <= 5000)) (PreH5 : ((@Forall Z) (Z.le (1)) al )) (PreH6 : ((@Forall2 Z Z) Z.le al bl )) (PreH7 : ((@Forall Z) (Z.ge (10000)) bl )),
  TT && emp 
|--
  “ (0 = (UnconstrainedRevenue (c) (((@sublist Z) (0) (0) (al))) (((@sublist Z) (0) (0) (bl))))) ”
  &&  “ (0 = (FreeCash (c) (((@sublist Z) (0) (0) (al))) (((@sublist Z) (0) (0) (bl))))) ”
  &&  “ (0 = (ListLib.sum (((@sublist Z) (0) (0) (al))))) ”
  &&  emp
).

Definition magic_items_entail_wit_1_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= c)) (PreH4 : (c <= 5000)) (PreH5 : ((@Forall Z) (Z.le (1)) al )) (PreH6 : ((@Forall2 Z Z) Z.le al bl )) (PreH7 : ((@Forall Z) (Z.ge (10000)) bl )),
  (0 = (UnconstrainedRevenue (c) (((@sublist Z) (0) (0) (al))) (((@sublist Z) (0) (0) (bl)))))
.

Definition magic_items_entail_wit_1_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= c)) (PreH4 : (c <= 5000)) (PreH5 : ((@Forall Z) (Z.le (1)) al )) (PreH6 : ((@Forall2 Z Z) Z.le al bl )) (PreH7 : ((@Forall Z) (Z.ge (10000)) bl )),
  (0 = (FreeCash (c) (((@sublist Z) (0) (0) (al))) (((@sublist Z) (0) (0) (bl)))))
.

Definition magic_items_entail_wit_1_split_goal_3 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= c)) (PreH4 : (c <= 5000)) (PreH5 : ((@Forall Z) (Z.le (1)) al )) (PreH6 : ((@Forall2 Z Z) Z.le al bl )) (PreH7 : ((@Forall Z) (Z.ge (10000)) bl )),
  (0 = (ListLib.sum (((@sublist Z) (0) (0) (al)))))
.

Definition magic_items_entail_wit_2_1 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((t + (Znth i al 0) ) = (ListLib.sum (((@sublist Z) (0) ((i + 1 )) (al))))) ”
  &&  “ (s = (FreeCash (c) (((@sublist Z) (0) ((i + 1 )) (al))) (((@sublist Z) (0) ((i + 1 )) (bl))))) ”
  &&  “ (((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) ) = (UnconstrainedRevenue (c) (((@sublist Z) (0) ((i + 1 )) (al))) (((@sublist Z) (0) ((i + 1 )) (bl))))) ”
  &&  “ (0 <= (t + (Znth i al 0) )) ”
  &&  “ ((t + (Znth i al 0) ) <= (10000 * (i + 1 ) )) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= (10000 * (i + 1 ) )) ”
  &&  “ (0 <= ((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) )) ”
  &&  “ (((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) ) <= (10000 * (i + 1 ) )) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  TT && emp 
|--
  “ (((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) ) <= (10000 * (i + 1 ) )) ”
  &&  “ (0 <= ((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) )) ”
  &&  “ ((t + (Znth i al 0) ) <= (10000 * (i + 1 ) )) ”
  &&  “ (0 <= (t + (Znth i al 0) )) ”
  &&  “ (((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) ) = (UnconstrainedRevenue (c) (((@sublist Z) (0) ((i + 1 )) (al))) (((@sublist Z) (0) ((i + 1 )) (bl))))) ”
  &&  “ (s = (FreeCash (c) (((@sublist Z) (0) ((i + 1 )) (al))) (((@sublist Z) (0) ((i + 1 )) (bl))))) ”
  &&  “ ((t + (Znth i al 0) ) = (ListLib.sum (((@sublist Z) (0) ((i + 1 )) (al))))) ”
  &&  emp
).

Definition magic_items_entail_wit_2_1_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) ) <= (10000 * (i + 1 ) ))
.

Definition magic_items_entail_wit_2_1_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (0 <= ((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) ))
.

Definition magic_items_entail_wit_2_1_split_goal_3 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  ((t + (Znth i al 0) ) <= (10000 * (i + 1 ) ))
.

Definition magic_items_entail_wit_2_1_split_goal_4 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (0 <= (t + (Znth i al 0) ))
.

Definition magic_items_entail_wit_2_1_split_goal_5 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (((ans + (Znth i al 0) ) + (((Znth i bl 0) - (Znth i al 0) ) - c ) ) = (UnconstrainedRevenue (c) (((@sublist Z) (0) ((i + 1 )) (al))) (((@sublist Z) (0) ((i + 1 )) (bl)))))
.

Definition magic_items_entail_wit_2_1_split_goal_6 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (s = (FreeCash (c) (((@sublist Z) (0) ((i + 1 )) (al))) (((@sublist Z) (0) ((i + 1 )) (bl)))))
.

Definition magic_items_entail_wit_2_1_split_goal_7 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  ((t + (Znth i al 0) ) = (ListLib.sum (((@sublist Z) (0) ((i + 1 )) (al)))))
.

Definition magic_items_entail_wit_2_2 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((t + (Znth i al 0) ) = (ListLib.sum (((@sublist Z) (0) ((i + 1 )) (al))))) ”
  &&  “ ((s + (Znth i al 0) ) = (FreeCash (c) (((@sublist Z) (0) ((i + 1 )) (al))) (((@sublist Z) (0) ((i + 1 )) (bl))))) ”
  &&  “ ((ans + (Znth i al 0) ) = (UnconstrainedRevenue (c) (((@sublist Z) (0) ((i + 1 )) (al))) (((@sublist Z) (0) ((i + 1 )) (bl))))) ”
  &&  “ (0 <= (t + (Znth i al 0) )) ”
  &&  “ ((t + (Znth i al 0) ) <= (10000 * (i + 1 ) )) ”
  &&  “ (0 <= (s + (Znth i al 0) )) ”
  &&  “ ((s + (Znth i al 0) ) <= (10000 * (i + 1 ) )) ”
  &&  “ (0 <= (ans + (Znth i al 0) )) ”
  &&  “ ((ans + (Znth i al 0) ) <= (10000 * (i + 1 ) )) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  TT && emp 
|--
  “ ((ans + (Znth i al 0) ) <= (10000 * (i + 1 ) )) ”
  &&  “ (0 <= (ans + (Znth i al 0) )) ”
  &&  “ ((s + (Znth i al 0) ) <= (10000 * (i + 1 ) )) ”
  &&  “ (0 <= (s + (Znth i al 0) )) ”
  &&  “ ((t + (Znth i al 0) ) <= (10000 * (i + 1 ) )) ”
  &&  “ (0 <= (t + (Znth i al 0) )) ”
  &&  “ ((ans + (Znth i al 0) ) = (UnconstrainedRevenue (c) (((@sublist Z) (0) ((i + 1 )) (al))) (((@sublist Z) (0) ((i + 1 )) (bl))))) ”
  &&  “ ((s + (Znth i al 0) ) = (FreeCash (c) (((@sublist Z) (0) ((i + 1 )) (al))) (((@sublist Z) (0) ((i + 1 )) (bl))))) ”
  &&  “ ((t + (Znth i al 0) ) = (ListLib.sum (((@sublist Z) (0) ((i + 1 )) (al))))) ”
  &&  emp
).

Definition magic_items_entail_wit_2_2_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  ((ans + (Znth i al 0) ) <= (10000 * (i + 1 ) ))
.

Definition magic_items_entail_wit_2_2_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (0 <= (ans + (Znth i al 0) ))
.

Definition magic_items_entail_wit_2_2_split_goal_3 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  ((s + (Znth i al 0) ) <= (10000 * (i + 1 ) ))
.

Definition magic_items_entail_wit_2_2_split_goal_4 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (0 <= (s + (Znth i al 0) ))
.

Definition magic_items_entail_wit_2_2_split_goal_5 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  ((t + (Znth i al 0) ) <= (10000 * (i + 1 ) ))
.

Definition magic_items_entail_wit_2_2_split_goal_6 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (0 <= (t + (Znth i al 0) ))
.

Definition magic_items_entail_wit_2_2_split_goal_7 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  ((ans + (Znth i al 0) ) = (UnconstrainedRevenue (c) (((@sublist Z) (0) ((i + 1 )) (al))) (((@sublist Z) (0) ((i + 1 )) (bl)))))
.

Definition magic_items_entail_wit_2_2_split_goal_8 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  ((s + (Znth i al 0) ) = (FreeCash (c) (((@sublist Z) (0) ((i + 1 )) (al))) (((@sublist Z) (0) ((i + 1 )) (bl)))))
.

Definition magic_items_entail_wit_2_2_split_goal_9 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  ((t + (Znth i al 0) ) = (ListLib.sum (((@sublist Z) (0) ((i + 1 )) (al)))))
.

Definition magic_items_entail_wit_3 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (s < c)) (PreH2 : (t >= c)) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (1)) al )) (PreH11 : ((@Forall2 Z Z) Z.le al bl )) (PreH12 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH13 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH14 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH16 : (0 <= t)) (PreH17 : (t <= (10000 * i ))) (PreH18 : (0 <= s)) (PreH19 : (s <= (10000 * i ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= (10000 * i ))),
  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "dp" ) ) 1 5001 )
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
|--
  EX (dl: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= (c - s )) ”
  &&  “ ((c - s ) <= c) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= ((c - s ) + 1 )) ”
  &&  “ ((c - s ) = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ (((@Znth Z) (0) (dl) (0)) = 0) ”
  &&  “ ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (1) (dl)) ) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.seg ( &( "dp" ) ) 0 1 dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) 1 5001 )
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (s < c)) (PreH4 : (t >= c)) (PreH5 : (i >= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= c)) (PreH9 : (c <= 5000)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((@Forall Z) (Z.le (1)) al )) (PreH13 : ((@Forall2 Z Z) Z.le al bl )) (PreH14 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH15 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH16 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH17 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH18 : (0 <= t)) (PreH19 : (t <= (10000 * i ))) (PreH20 : (0 <= s)) (PreH21 : (s <= (10000 * i ))) (PreH22 : (0 <= ans)) (PreH23 : (ans <= (10000 * i ))),
  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
|--
  EX (dl: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= (c - s )) ”
  &&  “ ((c - s ) <= c) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= ((c - s ) + 1 )) ”
  &&  “ ((c - s ) = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ (((@Znth Z) (0) (dl) (0)) = 0) ”
  &&  “ ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (1) (dl)) ) ”
  &&  (IntArray.seg ( &( "dp" ) ) 0 1 dl )
).

Definition magic_items_entail_wit_4 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (j: Z) (ans: Z)  (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (1 <= j)) (PreH9 : (j <= (k + 1 ))) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : (((@Znth Z) (0) (dl) (0)) = 0)) (PreH19 : ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (j) (dl)) )),
  (IntArray.seg ( &( "dp" ) ) 0 (j + 1 ) ((@app Z) (dl) (((@cons Z) (10000001) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (j + 1 ) 5001 )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
|--
  EX (dl_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (k + 1 )) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ (((@Znth Z) (0) (dl_2) (0)) = 0) ”
  &&  “ ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) ((j + 1 )) (dl_2)) ) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.seg ( &( "dp" ) ) 0 (j + 1 ) dl_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (j + 1 ) 5001 )
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (j: Z) (ans: Z)  (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (1 <= j)) (PreH9 : (j <= (k + 1 ))) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : (((@Znth Z) (0) (dl) (0)) = 0)) (PreH19 : ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (j) (dl)) )),
  TT && emp 
|--
  “ ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) ((j + 1 )) (((@app Z) (dl) (((@cons Z) (10000001) ((@nil Z))))))) ) ”
  &&  “ (((@Znth Z) (0) (((@app Z) (dl) (((@cons Z) (10000001) ((@nil Z)))))) (0)) = 0) ”
  &&  emp
).

Definition magic_items_entail_wit_4_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (j: Z) (ans: Z)  (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (1 <= j)) (PreH9 : (j <= (k + 1 ))) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : (((@Znth Z) (0) (dl) (0)) = 0)) (PreH19 : ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (j) (dl)) )),
  ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) ((j + 1 )) (((@app Z) (dl) (((@cons Z) (10000001) ((@nil Z))))))) )
.

Definition magic_items_entail_wit_4_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (j: Z) (ans: Z)  (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (1 <= j)) (PreH9 : (j <= (k + 1 ))) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : (((@Znth Z) (0) (dl) (0)) = 0)) (PreH19 : ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (j) (dl)) )),
  (((@Znth Z) (0) (((@app Z) (dl) (((@cons Z) (10000001) ((@nil Z)))))) (0)) = 0)
.

Definition magic_items_entail_wit_5 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (j: Z) (ans: Z)  (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (1 <= j)) (PreH9 : (j <= (k + 1 ))) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : (((@Znth Z) (0) (dl) (0)) = 0)) (PreH19 : ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (j) (dl)) )),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.seg ( &( "dp" ) ) 0 j dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) j 5001 )
|--
  EX (dl_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl_2 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl 0 q ((@Znth Z) (q) (dl_2) (0)) )) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (j: Z) (ans: Z)  (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (1 <= j)) (PreH9 : (j <= (k + 1 ))) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : (((@Znth Z) (0) (dl) (0)) = 0)) (PreH19 : ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (j) (dl)) )),
  TT && emp 
|--
  “ forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl 0 q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl ) ”
  &&  emp
).

Definition magic_items_entail_wit_5_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (j: Z) (ans: Z)  (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (1 <= j)) (PreH9 : (j <= (k + 1 ))) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : (((@Znth Z) (0) (dl) (0)) = 0)) (PreH19 : ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (j) (dl)) )),
  forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl 0 q ((@Znth Z) (q) (dl) (0)) ))
.

Definition magic_items_entail_wit_5_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (j: Z) (ans: Z)  (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (1 <= j)) (PreH9 : (j <= (k + 1 ))) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : (((@Znth Z) (0) (dl) (0)) = 0)) (PreH19 : ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (j) (dl)) )),
  ((@Forall Z) (Z.ge (10000001)) dl )
.

Definition magic_items_entail_wit_5_split_goal_3 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (j: Z) (ans: Z)  (PreH1 : (j > k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (1 <= j)) (PreH9 : (j <= (k + 1 ))) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : (((@Znth Z) (0) (dl) (0)) = 0)) (PreH19 : ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (j) (dl)) )),
  ((@Forall Z) (Z.le (0)) dl )
.

Definition magic_items_entail_wit_6 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH12 : (c <= (ListLib.sum (al)))) (PreH13 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= 10000000)) (PreH16 : ((@Forall Z) (Z.le (1)) al )) (PreH17 : ((@Forall2 Z Z) Z.le al bl )) (PreH18 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH19 : ((@Forall Z) (Z.le (0)) dl )) (PreH20 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  EX (dl_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= k) ”
  &&  “ (1 <= (Znth i al 0)) ”
  &&  “ ((((Znth i bl 0) - (Znth i al 0) ) - c ) = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c )) ”
  &&  “ (0 < (((Znth i bl 0) - (Znth i al 0) ) - c )) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl_2 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl_2) (0)) )) ”
  &&  “ forall (q : Z), (((k < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl_2) (0)) )) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH12 : (c <= (ListLib.sum (al)))) (PreH13 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= 10000000)) (PreH16 : ((@Forall Z) (Z.le (1)) al )) (PreH17 : ((@Forall2 Z Z) Z.le al bl )) (PreH18 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH19 : ((@Forall Z) (Z.le (0)) dl )) (PreH20 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  TT && emp 
|--
  “ forall (q : Z), (((k < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  “ (1 <= (Znth i al 0)) ”
  &&  emp
).

Definition magic_items_entail_wit_6_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH12 : (c <= (ListLib.sum (al)))) (PreH13 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= 10000000)) (PreH16 : ((@Forall Z) (Z.le (1)) al )) (PreH17 : ((@Forall2 Z Z) Z.le al bl )) (PreH18 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH19 : ((@Forall Z) (Z.le (0)) dl )) (PreH20 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  forall (q : Z), (((k < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))
.

Definition magic_items_entail_wit_6_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH12 : (c <= (ListLib.sum (al)))) (PreH13 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= 10000000)) (PreH16 : ((@Forall Z) (Z.le (1)) al )) (PreH17 : ((@Forall2 Z Z) Z.le al bl )) (PreH18 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH19 : ((@Forall Z) (Z.le (0)) dl )) (PreH20 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (1 <= (Znth i al 0))
.

Definition magic_items_entail_wit_7_1 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth 0 dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) < 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) ((@replace_Znth Z) (j) (((Znth 0 dl 0) + d )) (dl)) )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  EX (dl_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) <= k) ”
  &&  “ (1 <= (Znth i al 0)) ”
  &&  “ (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c )) ”
  &&  “ (0 < d) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl_2 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= (j - 1 ))) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl_2) (0)) )) ”
  &&  “ forall (q : Z), ((((j - 1 ) < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl_2) (0)) )) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth 0 dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) < 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  TT && emp 
|--
  “ forall (q : Z), ((((j - 1 ) < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (((@replace_Znth Z) (j) (((Znth 0 dl 0) + d )) (dl))) (0)) )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= (j - 1 ))) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (((@replace_Znth Z) (j) (((Znth 0 dl 0) + d )) (dl))) (0)) )) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) ((@replace_Znth Z) (j) (((Znth 0 dl 0) + d )) (dl)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (j) (((Znth 0 dl 0) + d )) (dl)) ) ”
  &&  emp
).

Definition magic_items_entail_wit_7_1_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth 0 dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) < 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  forall (q : Z), ((((j - 1 ) < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (((@replace_Znth Z) (j) (((Znth 0 dl 0) + d )) (dl))) (0)) ))
.

Definition magic_items_entail_wit_7_1_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth 0 dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) < 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  forall (q : Z), (((0 <= q) /\ (q <= (j - 1 ))) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (((@replace_Znth Z) (j) (((Znth 0 dl 0) + d )) (dl))) (0)) ))
.

Definition magic_items_entail_wit_7_1_split_goal_3 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth 0 dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) < 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  ((@Forall Z) (Z.ge (10000001)) ((@replace_Znth Z) (j) (((Znth 0 dl 0) + d )) (dl)) )
.

Definition magic_items_entail_wit_7_1_split_goal_4 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth 0 dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) < 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (j) (((Znth 0 dl 0) + d )) (dl)) )
.

Definition magic_items_entail_wit_7_2 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth (j - (Znth i al 0) ) dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) >= 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) ((@replace_Znth Z) (j) (((Znth (j - (Znth i al 0) ) dl 0) + d )) (dl)) )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  EX (dl_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) <= k) ”
  &&  “ (1 <= (Znth i al 0)) ”
  &&  “ (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c )) ”
  &&  “ (0 < d) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl_2 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= (j - 1 ))) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl_2) (0)) )) ”
  &&  “ forall (q : Z), ((((j - 1 ) < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl_2) (0)) )) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth (j - (Znth i al 0) ) dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) >= 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  TT && emp 
|--
  “ forall (q : Z), ((((j - 1 ) < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (((@replace_Znth Z) (j) (((Znth (j - (Znth i al 0) ) dl 0) + d )) (dl))) (0)) )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= (j - 1 ))) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (((@replace_Znth Z) (j) (((Znth (j - (Znth i al 0) ) dl 0) + d )) (dl))) (0)) )) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) ((@replace_Znth Z) (j) (((Znth (j - (Znth i al 0) ) dl 0) + d )) (dl)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (j) (((Znth (j - (Znth i al 0) ) dl 0) + d )) (dl)) ) ”
  &&  emp
).

Definition magic_items_entail_wit_7_2_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth (j - (Znth i al 0) ) dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) >= 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  forall (q : Z), ((((j - 1 ) < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (((@replace_Znth Z) (j) (((Znth (j - (Znth i al 0) ) dl 0) + d )) (dl))) (0)) ))
.

Definition magic_items_entail_wit_7_2_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth (j - (Znth i al 0) ) dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) >= 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  forall (q : Z), (((0 <= q) /\ (q <= (j - 1 ))) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (((@replace_Znth Z) (j) (((Znth (j - (Znth i al 0) ) dl 0) + d )) (dl))) (0)) ))
.

Definition magic_items_entail_wit_7_2_split_goal_3 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth (j - (Znth i al 0) ) dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) >= 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  ((@Forall Z) (Z.ge (10000001)) ((@replace_Znth Z) (j) (((Znth (j - (Znth i al 0) ) dl 0) + d )) (dl)) )
.

Definition magic_items_entail_wit_7_2_split_goal_4 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth (j - (Znth i al 0) ) dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) >= 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  ((@Forall Z) (Z.le (0)) ((@replace_Znth Z) (j) (((Znth (j - (Znth i al 0) ) dl 0) + d )) (dl)) )
.

Definition magic_items_entail_wit_7_3 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth 0 dl 0) + d ) >= (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) < 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  EX (dl_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) <= k) ”
  &&  “ (1 <= (Znth i al 0)) ”
  &&  “ (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c )) ”
  &&  “ (0 < d) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl_2 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= (j - 1 ))) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl_2) (0)) )) ”
  &&  “ forall (q : Z), ((((j - 1 ) < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl_2) (0)) )) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth 0 dl 0) + d ) >= (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) < 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  TT && emp 
|--
  “ forall (q : Z), ((((j - 1 ) < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= (j - 1 ))) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  emp
).

Definition magic_items_entail_wit_7_3_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth 0 dl 0) + d ) >= (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) < 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  forall (q : Z), ((((j - 1 ) < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))
.

Definition magic_items_entail_wit_7_3_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth 0 dl 0) + d ) >= (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) < 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  forall (q : Z), (((0 <= q) /\ (q <= (j - 1 ))) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))
.

Definition magic_items_entail_wit_7_4 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth (j - (Znth i al 0) ) dl 0) + d ) >= (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) >= 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  EX (dl_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) <= k) ”
  &&  “ (1 <= (Znth i al 0)) ”
  &&  “ (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c )) ”
  &&  “ (0 < d) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl_2 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= (j - 1 ))) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl_2) (0)) )) ”
  &&  “ forall (q : Z), ((((j - 1 ) < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl_2) (0)) )) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth (j - (Znth i al 0) ) dl 0) + d ) >= (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) >= 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  TT && emp 
|--
  “ forall (q : Z), ((((j - 1 ) < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= (j - 1 ))) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  emp
).

Definition magic_items_entail_wit_7_4_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth (j - (Znth i al 0) ) dl 0) + d ) >= (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) >= 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  forall (q : Z), ((((j - 1 ) < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))
.

Definition magic_items_entail_wit_7_4_split_goal_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth (j - (Znth i al 0) ) dl 0) + d ) >= (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) >= 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  forall (q : Z), (((0 <= q) /\ (q <= (j - 1 ))) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))
.

Definition magic_items_entail_wit_8_1 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= k)) (PreH12 : (1 <= (Znth i al 0))) (PreH13 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH14 : (0 < d)) (PreH15 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH16 : (c <= (ListLib.sum (al)))) (PreH17 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= 10000000)) (PreH20 : ((@Forall Z) (Z.le (1)) al )) (PreH21 : ((@Forall2 Z Z) Z.le al bl )) (PreH22 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH23 : ((@Forall Z) (Z.le (0)) dl )) (PreH24 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH26 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  EX (dl_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl_2 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl_2) (0)) )) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= k)) (PreH12 : (1 <= (Znth i al 0))) (PreH13 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH14 : (0 < d)) (PreH15 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH16 : (c <= (ListLib.sum (al)))) (PreH17 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= 10000000)) (PreH20 : ((@Forall Z) (Z.le (1)) al )) (PreH21 : ((@Forall2 Z Z) Z.le al bl )) (PreH22 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH23 : ((@Forall Z) (Z.le (0)) dl )) (PreH24 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH26 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  TT && emp 
|--
  “ forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  emp
).

Definition magic_items_entail_wit_8_1_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= k)) (PreH12 : (1 <= (Znth i al 0))) (PreH13 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH14 : (0 < d)) (PreH15 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH16 : (c <= (ListLib.sum (al)))) (PreH17 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= 10000000)) (PreH20 : ((@Forall Z) (Z.le (1)) al )) (PreH21 : ((@Forall2 Z Z) Z.le al bl )) (PreH22 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH23 : ((@Forall Z) (Z.le (0)) dl )) (PreH24 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH26 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))
.

Definition magic_items_entail_wit_8_2 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH12 : (c <= (ListLib.sum (al)))) (PreH13 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= 10000000)) (PreH16 : ((@Forall Z) (Z.le (1)) al )) (PreH17 : ((@Forall2 Z Z) Z.le al bl )) (PreH18 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH19 : ((@Forall Z) (Z.le (0)) dl )) (PreH20 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  EX (dl_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl_2 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl_2) (0)) )) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH12 : (c <= (ListLib.sum (al)))) (PreH13 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= 10000000)) (PreH16 : ((@Forall Z) (Z.le (1)) al )) (PreH17 : ((@Forall2 Z Z) Z.le al bl )) (PreH18 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH19 : ((@Forall Z) (Z.le (0)) dl )) (PreH20 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  TT && emp 
|--
  “ forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  emp
).

Definition magic_items_entail_wit_8_2_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH12 : (c <= (ListLib.sum (al)))) (PreH13 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= 10000000)) (PreH16 : ((@Forall Z) (Z.le (1)) al )) (PreH17 : ((@Forall2 Z Z) Z.le al bl )) (PreH18 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH19 : ((@Forall Z) (Z.le (0)) dl )) (PreH20 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))
.

Definition magic_items_entail_wit_9 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (MaximumMagicRevenue c al bl (ans - (Znth k dl 0) ) ) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
  **  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (MaximumMagicRevenue c al bl (ans - (Znth k dl 0) ) ) ”
  &&  (IntArray.undef_full ( &( "dp" ) ) 5001 )
).

Definition magic_items_entail_wit_9_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (MaximumMagicRevenue c al bl (ans - (Znth k dl 0) ) ) ”
.

Definition magic_items_entail_wit_9_split_goal_spatial :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  (IntArray.undef_full ( &( "dp" ) ) 5001 )
.

Definition magic_items_return_wit_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (result: Z)  (PreH1 : (MaximumMagicRevenue c al bl result )),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
|--
  “ (MaximumMagicRevenue c al bl result ) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
.

Definition magic_items_return_wit_2 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (s >= c)) (PreH2 : (t >= c)) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (1)) al )) (PreH11 : ((@Forall2 Z Z) Z.le al bl )) (PreH12 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH13 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH14 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH16 : (0 <= t)) (PreH17 : (t <= (10000 * i ))) (PreH18 : (0 <= s)) (PreH19 : (s <= (10000 * i ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
|--
  “ (MaximumMagicRevenue c al bl ans ) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (s >= c)) (PreH2 : (t >= c)) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (1)) al )) (PreH11 : ((@Forall2 Z Z) Z.le al bl )) (PreH12 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH13 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH14 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH16 : (0 <= t)) (PreH17 : (t <= (10000 * i ))) (PreH18 : (0 <= s)) (PreH19 : (s <= (10000 * i ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= (10000 * i ))),
  TT && emp 
|--
  “ (MaximumMagicRevenue c al bl ans ) ”
  &&  emp
).

Definition magic_items_return_wit_2_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (s >= c)) (PreH2 : (t >= c)) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (1)) al )) (PreH11 : ((@Forall2 Z Z) Z.le al bl )) (PreH12 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH13 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH14 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH16 : (0 <= t)) (PreH17 : (t <= (10000 * i ))) (PreH18 : (0 <= s)) (PreH19 : (s <= (10000 * i ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= (10000 * i ))),
  (MaximumMagicRevenue c al bl ans )
.

Definition magic_items_return_wit_3 :=
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (t < c)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
|--
  “ (MaximumMagicRevenue c al bl t ) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )
) \/
(
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (t < c)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  TT && emp 
|--
  “ (MaximumMagicRevenue c al bl t ) ”
  &&  emp
).

Definition magic_items_return_wit_3_split_goal_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (t < c)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (MaximumMagicRevenue c al bl t )
.

Definition magic_items_partial_solve_wit_1 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ (t = (ListLib.sum (((@sublist Z) (0) (i) (al))))) ”
  &&  “ (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl))))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl))))) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= (10000 * i )) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= (10000 * i )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= (10000 * i )) ”
  &&  (((b + (i * sizeof(INT)))) # Int  |-> (Znth i bl 0))
  **  (IntArray.missing_i b i 0 n bl )
  **  (IntArray.full a n al )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
.

Definition magic_items_partial_solve_wit_2 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full b n bl )
  **  (IntArray.full a n al )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ (t = (ListLib.sum (((@sublist Z) (0) (i) (al))))) ”
  &&  “ (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl))))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl))))) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= (10000 * i )) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= (10000 * i )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= (10000 * i )) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i al 0))
  **  (IntArray.missing_i a i 0 n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
.

Definition magic_items_partial_solve_wit_3 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ (t = (ListLib.sum (((@sublist Z) (0) (i) (al))))) ”
  &&  “ (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl))))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl))))) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= (10000 * i )) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= (10000 * i )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= (10000 * i )) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i al 0))
  **  (IntArray.missing_i a i 0 n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
.

Definition magic_items_partial_solve_wit_4 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : ((@Forall Z) (Z.le (1)) al )) (PreH9 : ((@Forall2 Z Z) Z.le al bl )) (PreH10 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH11 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH12 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH13 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (0 <= t)) (PreH15 : (t <= (10000 * i ))) (PreH16 : (0 <= s)) (PreH17 : (s <= (10000 * i ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ (t = (ListLib.sum (((@sublist Z) (0) (i) (al))))) ”
  &&  “ (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl))))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl))))) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= (10000 * i )) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= (10000 * i )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= (10000 * i )) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i al 0))
  **  (IntArray.missing_i a i 0 n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
.

Definition magic_items_partial_solve_wit_5 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Z) (Z.le (1)) al )) (PreH10 : ((@Forall2 Z Z) Z.le al bl )) (PreH11 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH12 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH13 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH14 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (0 <= t)) (PreH16 : (t <= (10000 * i ))) (PreH17 : (0 <= s)) (PreH18 : (s <= (10000 * i ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ ((((Znth i bl 0) - (Znth i al 0) ) - c ) <= 0) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ (t = (ListLib.sum (((@sublist Z) (0) (i) (al))))) ”
  &&  “ (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl))))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl))))) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= (10000 * i )) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= (10000 * i )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= (10000 * i )) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i al 0))
  **  (IntArray.missing_i a i 0 n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
.

Definition magic_items_partial_solve_wit_6 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (i: Z) (t: Z) (s: Z) (ans: Z)  (PreH1 : (s < c)) (PreH2 : (t >= c)) (PreH3 : (i >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Z) (Z.le (1)) al )) (PreH11 : ((@Forall2 Z Z) Z.le al bl )) (PreH12 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH13 : (t = (ListLib.sum (((@sublist Z) (0) (i) (al)))))) (PreH14 : (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH15 : (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl)))))) (PreH16 : (0 <= t)) (PreH17 : (t <= (10000 * i ))) (PreH18 : (0 <= s)) (PreH19 : (s <= (10000 * i ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= (10000 * i ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_full ( &( "dp" ) ) 5001 )
|--
  “ (s < c) ”
  &&  “ (t >= c) ”
  &&  “ (i >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ (t = (ListLib.sum (((@sublist Z) (0) (i) (al))))) ”
  &&  “ (s = (FreeCash (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl))))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (((@sublist Z) (0) (i) (al))) (((@sublist Z) (0) (i) (bl))))) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= (10000 * i )) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= (10000 * i )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= (10000 * i )) ”
  &&  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) 1 5001 )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
.

Definition magic_items_partial_solve_wit_7 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (j: Z) (ans: Z)  (PreH1 : (j <= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (1 <= j)) (PreH9 : (j <= (k + 1 ))) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : (((@Znth Z) (0) (dl) (0)) = 0)) (PreH19 : ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (j) (dl)) )),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.seg ( &( "dp" ) ) 0 j dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) j 5001 )
|--
  “ (j <= k) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (k + 1 )) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ (((@Znth Z) (0) (dl) (0)) = 0) ”
  &&  “ ((@Forall Z) ((@eq Z) (10000001)) ((@sublist Z) (1) (j) (dl)) ) ”
  &&  (((( &( "dp" ) ) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (j + 1 ) 5001 )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.seg ( &( "dp" ) ) 0 j dl )
.

Definition magic_items_partial_solve_wit_8 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  (((b + (i * sizeof(INT)))) # Int  |-> (Znth i bl 0))
  **  (IntArray.missing_i b i 0 n bl )
  **  (IntArray.full a n al )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
.

Definition magic_items_partial_solve_wit_9 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full b n bl )
  **  (IntArray.full a n al )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i al 0))
  **  (IntArray.missing_i a i 0 n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
.

Definition magic_items_partial_solve_wit_10 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= k)) (PreH12 : (1 <= (Znth i al 0))) (PreH13 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH14 : (0 < d)) (PreH15 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH16 : (c <= (ListLib.sum (al)))) (PreH17 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= 10000000)) (PreH20 : ((@Forall Z) (Z.le (1)) al )) (PreH21 : ((@Forall2 Z Z) Z.le al bl )) (PreH22 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH23 : ((@Forall Z) (Z.le (0)) dl )) (PreH24 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH26 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (j > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= (Znth i al 0)) ”
  &&  “ (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c )) ”
  &&  “ (0 < d) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  “ forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i al 0))
  **  (IntArray.missing_i a i 0 n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
.

Definition magic_items_partial_solve_wit_11 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : ((j - (Znth i al 0) ) < 0)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= k)) (PreH13 : (1 <= (Znth i al 0))) (PreH14 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH15 : (0 < d)) (PreH16 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH17 : (c <= (ListLib.sum (al)))) (PreH18 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= 10000000)) (PreH21 : ((@Forall Z) (Z.le (1)) al )) (PreH22 : ((@Forall2 Z Z) Z.le al bl )) (PreH23 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH24 : ((@Forall Z) (Z.le (0)) dl )) (PreH25 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH27 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((j - (Znth i al 0) ) < 0) ”
  &&  “ (j > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= (Znth i al 0)) ”
  &&  “ (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c )) ”
  &&  “ (0 < d) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  “ forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 dl 0))
  **  (IntArray.missing_i ( &( "dp" ) ) 0 0 (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
.

Definition magic_items_partial_solve_wit_12 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : ((j - (Znth i al 0) ) >= 0)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= k)) (PreH13 : (1 <= (Znth i al 0))) (PreH14 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH15 : (0 < d)) (PreH16 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH17 : (c <= (ListLib.sum (al)))) (PreH18 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= 10000000)) (PreH21 : ((@Forall Z) (Z.le (1)) al )) (PreH22 : ((@Forall2 Z Z) Z.le al bl )) (PreH23 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH24 : ((@Forall Z) (Z.le (0)) dl )) (PreH25 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH27 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((j - (Znth i al 0) ) >= 0) ”
  &&  “ (j > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= (Znth i al 0)) ”
  &&  “ (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c )) ”
  &&  “ (0 < d) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  “ forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  (((( &( "dp" ) ) + ((j - (Znth i al 0) ) * sizeof(INT)))) # Int  |-> (Znth (j - (Znth i al 0) ) dl 0))
  **  (IntArray.missing_i ( &( "dp" ) ) (j - (Znth i al 0) ) 0 (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
.

Definition magic_items_partial_solve_wit_13 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : ((j - (Znth i al 0) ) < 0)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= k)) (PreH13 : (1 <= (Znth i al 0))) (PreH14 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH15 : (0 < d)) (PreH16 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH17 : (c <= (ListLib.sum (al)))) (PreH18 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= 10000000)) (PreH21 : ((@Forall Z) (Z.le (1)) al )) (PreH22 : ((@Forall2 Z Z) Z.le al bl )) (PreH23 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH24 : ((@Forall Z) (Z.le (0)) dl )) (PreH25 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH27 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((j - (Znth i al 0) ) < 0) ”
  &&  “ (j > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= (Znth i al 0)) ”
  &&  “ (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c )) ”
  &&  “ (0 < d) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  “ forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  (((( &( "dp" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth j dl 0))
  **  (IntArray.missing_i ( &( "dp" ) ) j 0 (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
.

Definition magic_items_partial_solve_wit_14 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : ((j - (Znth i al 0) ) >= 0)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 5000)) (PreH7 : (1 <= k)) (PreH8 : (k <= c)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= k)) (PreH13 : (1 <= (Znth i al 0))) (PreH14 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH15 : (0 < d)) (PreH16 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH17 : (c <= (ListLib.sum (al)))) (PreH18 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= 10000000)) (PreH21 : ((@Forall Z) (Z.le (1)) al )) (PreH22 : ((@Forall2 Z Z) Z.le al bl )) (PreH23 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH24 : ((@Forall Z) (Z.le (0)) dl )) (PreH25 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH27 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ ((j - (Znth i al 0) ) >= 0) ”
  &&  “ (j > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= (Znth i al 0)) ”
  &&  “ (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c )) ”
  &&  “ (0 < d) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  “ forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  (((( &( "dp" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth j dl 0))
  **  (IntArray.missing_i ( &( "dp" ) ) j 0 (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
.

Definition magic_items_partial_solve_wit_15 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth 0 dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) < 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (((Znth 0 dl 0) + d ) < (Znth j dl 0)) ”
  &&  “ ((j - (Znth i al 0) ) < 0) ”
  &&  “ (j > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= (Znth i al 0)) ”
  &&  “ (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c )) ”
  &&  “ (0 < d) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  “ forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  (((( &( "dp" ) ) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "dp" ) ) j 0 (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
.

Definition magic_items_partial_solve_wit_16 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (j: Z) (d: Z) (ans: Z)  (PreH1 : (((Znth (j - (Znth i al 0) ) dl 0) + d ) < (Znth j dl 0))) (PreH2 : ((j - (Znth i al 0) ) >= 0)) (PreH3 : (j > 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 5000)) (PreH8 : (1 <= k)) (PreH9 : (k <= c)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= k)) (PreH14 : (1 <= (Znth i al 0))) (PreH15 : (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c ))) (PreH16 : (0 < d)) (PreH17 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH18 : (c <= (ListLib.sum (al)))) (PreH19 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= 10000000)) (PreH22 : ((@Forall Z) (Z.le (1)) al )) (PreH23 : ((@Forall2 Z Z) Z.le al bl )) (PreH24 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH25 : ((@Forall Z) (Z.le (0)) dl )) (PreH26 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))) (PreH28 : forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (((Znth (j - (Znth i al 0) ) dl 0) + d ) < (Znth j dl 0)) ”
  &&  “ ((j - (Znth i al 0) ) >= 0) ”
  &&  “ (j > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= k) ”
  &&  “ (1 <= (Znth i al 0)) ”
  &&  “ (d = ((((@Znth Z) (i) (bl) (0)) - ((@Znth Z) (i) (al) (0)) ) - c )) ”
  &&  “ (0 < d) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= j)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  “ forall (q : Z), (((j < q) /\ (q <= k)) -> (MinimumSacrifice c al bl (i + 1 ) q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  (((( &( "dp" ) ) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "dp" ) ) j 0 (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
.

Definition magic_items_partial_solve_wit_17 :=
forall (al: (@list Z)) (bl: (@list Z)) (n: Z) (c: Z) (a: Z) (b: Z) (dl: (@list Z)) (k: Z) (i: Z) (ans: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= c)) (PreH5 : (c <= 5000)) (PreH6 : (1 <= k)) (PreH7 : (k <= c)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (k = (c - (FreeCash (c) (al) (bl)) ))) (PreH11 : (c <= (ListLib.sum (al)))) (PreH12 : (ans = (UnconstrainedRevenue (c) (al) (bl)))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= 10000000)) (PreH15 : ((@Forall Z) (Z.le (1)) al )) (PreH16 : ((@Forall2 Z Z) Z.le al bl )) (PreH17 : ((@Forall Z) (Z.ge (10000)) bl )) (PreH18 : ((@Forall Z) (Z.le (0)) dl )) (PreH19 : ((@Forall Z) (Z.ge (10000001)) dl )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) ))),
  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.full ( &( "dp" ) ) (k + 1 ) dl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
|--
  “ (i >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (k = (c - (FreeCash (c) (al) (bl)) )) ”
  &&  “ (c <= (ListLib.sum (al))) ”
  &&  “ (ans = (UnconstrainedRevenue (c) (al) (bl))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 10000000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  “ ((@Forall Z) (Z.le (0)) dl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000001)) dl ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= k)) -> (MinimumSacrifice c al bl i q ((@Znth Z) (q) (dl) (0)) )) ”
  &&  (((( &( "dp" ) ) + (k * sizeof(INT)))) # Int  |-> (Znth k dl 0))
  **  (IntArray.missing_i ( &( "dp" ) ) k 0 (k + 1 ) dl )
  **  (IntArray.full a n al )
  **  (IntArray.full b n bl )
  **  (IntArray.undef_seg ( &( "dp" ) ) (k + 1 ) 5001 )
.

Module Type VC_Correct.


Axiom proof_of_magic_items_safety_wit_1 : magic_items_safety_wit_1.
Axiom proof_of_magic_items_safety_wit_2 : magic_items_safety_wit_2.
Axiom proof_of_magic_items_safety_wit_3 : magic_items_safety_wit_3.
Axiom proof_of_magic_items_safety_wit_4 : magic_items_safety_wit_4.
Axiom proof_of_magic_items_safety_wit_5 : magic_items_safety_wit_5.
Axiom proof_of_magic_items_safety_wit_6 : magic_items_safety_wit_6.
Axiom proof_of_magic_items_safety_wit_7 : magic_items_safety_wit_7.
Axiom proof_of_magic_items_safety_wit_8 : magic_items_safety_wit_8.
Axiom proof_of_magic_items_safety_wit_9 : magic_items_safety_wit_9.
Axiom proof_of_magic_items_safety_wit_10 : magic_items_safety_wit_10.
Axiom proof_of_magic_items_safety_wit_11 : magic_items_safety_wit_11.
Axiom proof_of_magic_items_safety_wit_12 : magic_items_safety_wit_12.
Axiom proof_of_magic_items_safety_wit_13 : magic_items_safety_wit_13.
Axiom proof_of_magic_items_safety_wit_14 : magic_items_safety_wit_14.
Axiom proof_of_magic_items_safety_wit_15 : magic_items_safety_wit_15.
Axiom proof_of_magic_items_safety_wit_16 : magic_items_safety_wit_16.
Axiom proof_of_magic_items_safety_wit_17 : magic_items_safety_wit_17.
Axiom proof_of_magic_items_safety_wit_18 : magic_items_safety_wit_18.
Axiom proof_of_magic_items_safety_wit_19 : magic_items_safety_wit_19.
Axiom proof_of_magic_items_safety_wit_20 : magic_items_safety_wit_20.
Axiom proof_of_magic_items_safety_wit_21 : magic_items_safety_wit_21.
Axiom proof_of_magic_items_safety_wit_22 : magic_items_safety_wit_22.
Axiom proof_of_magic_items_safety_wit_23 : magic_items_safety_wit_23.
Axiom proof_of_magic_items_safety_wit_24 : magic_items_safety_wit_24.
Axiom proof_of_magic_items_safety_wit_25 : magic_items_safety_wit_25.
Axiom proof_of_magic_items_safety_wit_26 : magic_items_safety_wit_26.
Axiom proof_of_magic_items_safety_wit_27 : magic_items_safety_wit_27.
Axiom proof_of_magic_items_safety_wit_28 : magic_items_safety_wit_28.
Axiom proof_of_magic_items_safety_wit_29 : magic_items_safety_wit_29.
Axiom proof_of_magic_items_safety_wit_30 : magic_items_safety_wit_30.
Axiom proof_of_magic_items_safety_wit_31 : magic_items_safety_wit_31.
Axiom proof_of_magic_items_safety_wit_32 : magic_items_safety_wit_32.
Axiom proof_of_magic_items_safety_wit_33 : magic_items_safety_wit_33.
Axiom proof_of_magic_items_safety_wit_34 : magic_items_safety_wit_34.
Axiom proof_of_magic_items_safety_wit_35 : magic_items_safety_wit_35.
Axiom proof_of_magic_items_safety_wit_36 : magic_items_safety_wit_36.
Axiom proof_of_magic_items_safety_wit_37 : magic_items_safety_wit_37.
Axiom proof_of_magic_items_safety_wit_38 : magic_items_safety_wit_38.
Axiom proof_of_magic_items_safety_wit_39 : magic_items_safety_wit_39.
Axiom proof_of_magic_items_safety_wit_40 : magic_items_safety_wit_40.
Axiom proof_of_magic_items_safety_wit_41 : magic_items_safety_wit_41.
Axiom proof_of_magic_items_safety_wit_42 : magic_items_safety_wit_42.
Axiom proof_of_magic_items_safety_wit_43 : magic_items_safety_wit_43.
Axiom proof_of_magic_items_safety_wit_44 : magic_items_safety_wit_44.
Axiom proof_of_magic_items_safety_wit_45 : magic_items_safety_wit_45.
Axiom proof_of_magic_items_entail_wit_1 : magic_items_entail_wit_1.
Axiom proof_of_magic_items_entail_wit_2_1 : magic_items_entail_wit_2_1.
Axiom proof_of_magic_items_entail_wit_2_2 : magic_items_entail_wit_2_2.
Axiom proof_of_magic_items_entail_wit_3 : magic_items_entail_wit_3.
Axiom proof_of_magic_items_entail_wit_4 : magic_items_entail_wit_4.
Axiom proof_of_magic_items_entail_wit_5 : magic_items_entail_wit_5.
Axiom proof_of_magic_items_entail_wit_6 : magic_items_entail_wit_6.
Axiom proof_of_magic_items_entail_wit_7_1 : magic_items_entail_wit_7_1.
Axiom proof_of_magic_items_entail_wit_7_2 : magic_items_entail_wit_7_2.
Axiom proof_of_magic_items_entail_wit_7_3 : magic_items_entail_wit_7_3.
Axiom proof_of_magic_items_entail_wit_7_4 : magic_items_entail_wit_7_4.
Axiom proof_of_magic_items_entail_wit_8_1 : magic_items_entail_wit_8_1.
Axiom proof_of_magic_items_entail_wit_8_2 : magic_items_entail_wit_8_2.
Axiom proof_of_magic_items_entail_wit_9 : magic_items_entail_wit_9.
Axiom proof_of_magic_items_return_wit_1 : magic_items_return_wit_1.
Axiom proof_of_magic_items_return_wit_2 : magic_items_return_wit_2.
Axiom proof_of_magic_items_return_wit_3 : magic_items_return_wit_3.
Axiom proof_of_magic_items_partial_solve_wit_1 : magic_items_partial_solve_wit_1.
Axiom proof_of_magic_items_partial_solve_wit_2 : magic_items_partial_solve_wit_2.
Axiom proof_of_magic_items_partial_solve_wit_3 : magic_items_partial_solve_wit_3.
Axiom proof_of_magic_items_partial_solve_wit_4 : magic_items_partial_solve_wit_4.
Axiom proof_of_magic_items_partial_solve_wit_5 : magic_items_partial_solve_wit_5.
Axiom proof_of_magic_items_partial_solve_wit_6 : magic_items_partial_solve_wit_6.
Axiom proof_of_magic_items_partial_solve_wit_7 : magic_items_partial_solve_wit_7.
Axiom proof_of_magic_items_partial_solve_wit_8 : magic_items_partial_solve_wit_8.
Axiom proof_of_magic_items_partial_solve_wit_9 : magic_items_partial_solve_wit_9.
Axiom proof_of_magic_items_partial_solve_wit_10 : magic_items_partial_solve_wit_10.
Axiom proof_of_magic_items_partial_solve_wit_11 : magic_items_partial_solve_wit_11.
Axiom proof_of_magic_items_partial_solve_wit_12 : magic_items_partial_solve_wit_12.
Axiom proof_of_magic_items_partial_solve_wit_13 : magic_items_partial_solve_wit_13.
Axiom proof_of_magic_items_partial_solve_wit_14 : magic_items_partial_solve_wit_14.
Axiom proof_of_magic_items_partial_solve_wit_15 : magic_items_partial_solve_wit_15.
Axiom proof_of_magic_items_partial_solve_wit_16 : magic_items_partial_solve_wit_16.
Axiom proof_of_magic_items_partial_solve_wit_17 : magic_items_partial_solve_wit_17.

End VC_Correct.
