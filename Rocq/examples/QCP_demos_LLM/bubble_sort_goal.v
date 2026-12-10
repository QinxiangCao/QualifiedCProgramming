From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.bubble_sort_lib.
Local Open Scope sac.

Module Specs.
Module bubble_sort_alter1.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  (IntArray.full arr n l1 )))
  F.
End bubble_sort_alter1.
Module bubble_sort_alter.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  (IntArray.full arr n l1 )))
  F.
End bubble_sort_alter.
Module bubble_sort.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  (IntArray.full arr n l1 )))
  F.
End bubble_sort.
End Specs.

Module FnPtrSpec.
Module bubble_sort_alter1.
Definition default : Assertion :=
  func_ptr_spec ( &( "bubble_sort_alter1" ) ) Specs.bubble_sort_alter1.default.
End bubble_sort_alter1.
Module bubble_sort_alter.
Definition default : Assertion :=
  func_ptr_spec ( &( "bubble_sort_alter" ) ) Specs.bubble_sort_alter.default.
End bubble_sort_alter.
Module bubble_sort.
Definition default : Assertion :=
  func_ptr_spec ( &( "bubble_sort" ) ) Specs.bubble_sort.default.
End bubble_sort.
End FnPtrSpec.

(*----- Function bubble_sort -----*)

Definition bubble_sort_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bubble_sort_safety_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i <= (n - 1 ))) (PreH5 : (Permutation l a )) (PreH6 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH7 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n a )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition bubble_sort_safety_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z)  (PreH1 : (n = 0)) (PreH2 : (i = 0)) (PreH3 : (((@Zlength Z) (l)) = n)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition bubble_sort_safety_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z)  (PreH1 : (n = 0)) (PreH2 : (i = 0)) (PreH3 : (((@Zlength Z) (l)) = n)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_safety_wit_5 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i <= (n - 1 ))) (PreH5 : (Permutation l a )) (PreH6 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH7 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n a )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_safety_wit_6 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (n = 0)) (PreH3 : (i = 0)) (PreH4 : (((@Zlength Z) (l)) = n)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ False ”
.

Definition bubble_sort_safety_wit_7 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n a )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bubble_sort_safety_wit_8 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (a)) = n)) (PreH2 : (0 <= i)) (PreH3 : (i < (n - 1 ))) (PreH4 : (0 <= j)) (PreH5 : (j <= ((n - 1 ) - i ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a )
|--
  “ (((n - 1 ) - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n - 1 ) - i )) ”
.

Definition bubble_sort_safety_wit_9 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (a)) = n)) (PreH2 : (0 <= i)) (PreH3 : (i < (n - 1 ))) (PreH4 : (0 <= j)) (PreH5 : (j <= ((n - 1 ) - i ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition bubble_sort_safety_wit_10 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (a)) = n)) (PreH2 : (0 <= i)) (PreH3 : (i < (n - 1 ))) (PreH4 : (0 <= j)) (PreH5 : (j <= ((n - 1 ) - i ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_safety_wit_11 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - i ))) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i ))) (PreH7 : (Permutation l a )) (PreH8 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n a )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition bubble_sort_safety_wit_12 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - i ))) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i ))) (PreH7 : (Permutation l a )) (PreH8 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n a )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_safety_wit_13 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n a )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j a 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition bubble_sort_safety_wit_14 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n a )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j a 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_safety_wit_15 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a)) )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j a 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition bubble_sort_safety_wit_16 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a)) )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j a 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_safety_wit_17 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n ((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition bubble_sort_safety_wit_18 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n ((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_safety_wit_19 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) <= (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n a )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition bubble_sort_safety_wit_20 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) <= (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n a )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_safety_wit_21 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i ))) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i ))) (PreH7 : (Permutation l a )) (PreH8 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition bubble_sort_safety_wit_22 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i ))) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i ))) (PreH7 : (Permutation l a )) (PreH8 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_entail_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)),
  (IntArray.full arr n l )
|--
  (“ (n = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (IntArray.full arr n l ))
  ||
  (EX (a: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - 0 )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - 0 ))) /\ ((n - 0 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  (IntArray.full arr n a ))
.

Definition bubble_sort_entail_wit_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))),
  (IntArray.full arr n a )
|--
  EX (a_2: (@list Z)) ,
  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((n - 1 ) - i )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < 0)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (0) (a_2) (0)))) ”
  &&  (IntArray.full arr n a_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < 0)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (0) (a) (0)))) ”
  &&  emp
).

Definition bubble_sort_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))),
  forall (p : Z), (((0 <= p) /\ (p < 0)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (0) (a) (0))))
.

Definition bubble_sort_entail_wit_3_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n ((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a)))) )
|--
  EX (a_2: (@list Z)) ,
  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((n - 1 ) - i )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) ((j + 1 )) (a_2) (0)))) ”
  &&  (IntArray.full arr n a_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a))))) (0)) <= ((@Znth Z) ((j + 1 )) (((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a))))) (0)))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a))))) (0)) <= ((@Znth Z) (q) (((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a))))) (0)))) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a)))))) ) ”
  &&  “ (Permutation l ((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a)))) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a)))))) = n) ”
  &&  emp
).

Definition bubble_sort_entail_wit_3_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a))))) (0)) <= ((@Znth Z) ((j + 1 )) (((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a))))) (0))))
.

Definition bubble_sort_entail_wit_3_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a))))) (0)) <= ((@Znth Z) (q) (((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a))))) (0))))
.

Definition bubble_sort_entail_wit_3_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (increasing ((@sublist Z) ((n - i )) (n) (((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a)))))) )
.

Definition bubble_sort_entail_wit_3_1_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (Permutation l ((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a)))) )
.

Definition bubble_sort_entail_wit_3_1_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (((@Zlength Z) (((@replace_Znth Z) ((j + 1 )) ((Znth j a 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a)))))) = n)
.

Definition bubble_sort_entail_wit_3_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) <= (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n a )
|--
  EX (a_2: (@list Z)) ,
  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((n - 1 ) - i )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) ((j + 1 )) (a_2) (0)))) ”
  &&  (IntArray.full arr n a_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) <= (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) ((j + 1 )) (a) (0)))) ”
  &&  emp
).

Definition bubble_sort_entail_wit_3_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) <= (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) ((j + 1 )) (a) (0))))
.

Definition bubble_sort_entail_wit_4 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i ))) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i ))) (PreH7 : (Permutation l a )) (PreH8 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a )
|--
  EX (a_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n - 1 )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - (i + 1 ) )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - (i + 1 ) ))) /\ ((n - (i + 1 ) ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  (IntArray.full arr n a_2 )
  **  ((( &( "j" ) )) # Int  |->_)
) \/
(
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i ))) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i ))) (PreH7 : (Permutation l a )) (PreH8 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  TT && emp 
|--
  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - (i + 1 ) ))) /\ ((n - (i + 1 ) ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (increasing ((@sublist Z) ((n - (i + 1 ) )) (n) (a)) ) ”
  &&  emp
).

Definition bubble_sort_entail_wit_4_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i ))) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i ))) (PreH7 : (Permutation l a )) (PreH8 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - (i + 1 ) ))) /\ ((n - (i + 1 ) ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))
.

Definition bubble_sort_entail_wit_4_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i ))) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i ))) (PreH7 : (Permutation l a )) (PreH8 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (increasing ((@sublist Z) ((n - (i + 1 ) )) (n) (a)) )
.

Definition bubble_sort_return_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (n = 0)) (PreH3 : (i = 0)) (PreH4 : (((@Zlength Z) (l)) = n)),
  (IntArray.full arr n l )
|--
  EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  (IntArray.full arr n l1 )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (n = 0)) (PreH3 : (i = 0)) (PreH4 : (((@Zlength Z) (l)) = n)),
  TT && emp 
|--
  “ (increasing l ) ”
  &&  “ (Permutation l l ) ”
  &&  emp
).

Definition bubble_sort_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (n = 0)) (PreH3 : (i = 0)) (PreH4 : (((@Zlength Z) (l)) = n)),
  (increasing l )
.

Definition bubble_sort_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (n = 0)) (PreH3 : (i = 0)) (PreH4 : (((@Zlength Z) (l)) = n)),
  (Permutation l l )
.

Definition bubble_sort_return_wit_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))),
  (IntArray.full arr n a )
|--
  EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  (IntArray.full arr n l1 )
) \/
(
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))),
  TT && emp 
|--
  “ (increasing a ) ”
  &&  emp
).

Definition bubble_sort_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))),
  (increasing a )
.

Definition bubble_sort_partial_solve_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - i ))) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i ))) (PreH7 : (Permutation l a )) (PreH8 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n a )
|--
  “ (j < ((n - 1 ) - i )) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0)))) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth j a 0))
  **  (IntArray.missing_i arr j 0 n a )
.

Definition bubble_sort_partial_solve_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - i ))) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i ))) (PreH7 : (Permutation l a )) (PreH8 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n a )
|--
  “ (j < ((n - 1 ) - i )) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0)))) ”
  &&  (((arr + ((j + 1 ) * sizeof(INT)))) # Int  |-> (Znth (j + 1 ) a 0))
  **  (IntArray.missing_i arr (j + 1 ) 0 n a )
.

Definition bubble_sort_partial_solve_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n a )
|--
  “ ((Znth j a 0) > (Znth (j + 1 ) a 0)) ”
  &&  “ (j < ((n - 1 ) - i )) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0)))) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth j a 0))
  **  (IntArray.missing_i arr j 0 n a )
.

Definition bubble_sort_partial_solve_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n a )
|--
  “ ((Znth j a 0) > (Znth (j + 1 ) a 0)) ”
  &&  “ (j < ((n - 1 ) - i )) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0)))) ”
  &&  (((arr + ((j + 1 ) * sizeof(INT)))) # Int  |-> (Znth (j + 1 ) a 0))
  **  (IntArray.missing_i arr (j + 1 ) 0 n a )
.

Definition bubble_sort_partial_solve_wit_5 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n a )
|--
  “ ((Znth j a 0) > (Znth (j + 1 ) a 0)) ”
  &&  “ (j < ((n - 1 ) - i )) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0)))) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i arr j 0 n a )
.

Definition bubble_sort_partial_solve_wit_6 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) > (Znth (j + 1 ) a 0))) (PreH2 : (j < ((n - 1 ) - i ))) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i ))) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0))))),
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a)) )
|--
  “ ((Znth j a 0) > (Znth (j + 1 ) a 0)) ”
  &&  “ (j < ((n - 1 ) - i )) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (j) (a) (0)))) ”
  &&  (((arr + ((j + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i arr (j + 1 ) 0 n ((@replace_Znth Z) (j) ((Znth (j + 1 ) a 0)) (a)) )
.

(*----- Function bubble_sort_alter -----*)

Definition bubble_sort_alter_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ ((False \/ (True /\ (n = 0))) \/ (True /\ (n > 0))) ”
.

Definition bubble_sort_alter_safety_wit_2_zero :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n = 0)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bubble_sort_alter_safety_wit_3_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n > 0)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bubble_sort_alter_safety_wit_4_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i <= (n - 1 ))) (PreH5 : (Permutation l a )) (PreH6 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH7 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH8 : (n >= 0)) (PreH9 : (n <= 100000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n a )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition bubble_sort_alter_safety_wit_5_zero :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z)  (PreH1 : (n = 0)) (PreH2 : (i = 0)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n >= 0)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (n = 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition bubble_sort_alter_safety_wit_6_zero :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z)  (PreH1 : (n = 0)) (PreH2 : (i = 0)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n >= 0)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (n = 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter_safety_wit_7_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i <= (n - 1 ))) (PreH5 : (Permutation l a )) (PreH6 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH7 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH8 : (n >= 0)) (PreH9 : (n <= 100000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n a )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter_safety_wit_8_zero :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (n = 0)) (PreH3 : (i = 0)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (n >= 0)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n = 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ False ”
.

Definition bubble_sort_alter_safety_wit_9_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : (n >= 0)) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n a )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bubble_sort_alter_safety_wit_10_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (((@Zlength Z) (a_2)) = n)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 < (n - 1 ))) (PreH4 : (0 <= j)) (PreH5 : (j <= ((n - 1 ) - i_2 ))) (PreH6 : (Permutation l a_2 )) (PreH7 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH10 : (i < (n - 1 ))) (PreH11 : (1 <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (0 <= i)) (PreH14 : (i <= (n - 1 ))) (PreH15 : (Permutation l a )) (PreH16 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH17 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH18 : (n >= 0)) (PreH19 : (n <= 100000)) (PreH20 : (((@Zlength Z) (l)) = n)) (PreH21 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a_2 )
|--
  “ (((n - 1 ) - i_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n - 1 ) - i_2 )) ”
.

Definition bubble_sort_alter_safety_wit_11_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (((@Zlength Z) (a_2)) = n)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 < (n - 1 ))) (PreH4 : (0 <= j)) (PreH5 : (j <= ((n - 1 ) - i_2 ))) (PreH6 : (Permutation l a_2 )) (PreH7 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH10 : (i < (n - 1 ))) (PreH11 : (1 <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (0 <= i)) (PreH14 : (i <= (n - 1 ))) (PreH15 : (Permutation l a )) (PreH16 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH17 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH18 : (n >= 0)) (PreH19 : (n <= 100000)) (PreH20 : (((@Zlength Z) (l)) = n)) (PreH21 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a_2 )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition bubble_sort_alter_safety_wit_12_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (((@Zlength Z) (a_2)) = n)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 < (n - 1 ))) (PreH4 : (0 <= j)) (PreH5 : (j <= ((n - 1 ) - i_2 ))) (PreH6 : (Permutation l a_2 )) (PreH7 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH10 : (i < (n - 1 ))) (PreH11 : (1 <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (0 <= i)) (PreH14 : (i <= (n - 1 ))) (PreH15 : (Permutation l a )) (PreH16 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH17 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH18 : (n >= 0)) (PreH19 : (n <= 100000)) (PreH20 : (((@Zlength Z) (l)) = n)) (PreH21 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a_2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter_safety_wit_13_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  (IntArray.full arr n a_2 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition bubble_sort_alter_safety_wit_14_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  (IntArray.full arr n a_2 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter_safety_wit_15_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j a_2 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition bubble_sort_alter_safety_wit_16_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j a_2 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter_safety_wit_17_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)) )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j a_2 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition bubble_sort_alter_safety_wit_18_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)) )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j a_2 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter_safety_wit_19_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n ((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition bubble_sort_alter_safety_wit_20_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n ((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter_safety_wit_21_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) <= (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition bubble_sort_alter_safety_wit_22_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) <= (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter_safety_wit_23_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a_2 )
|--
  “ ((i_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i_2 + 1 )) ”
.

Definition bubble_sort_alter_safety_wit_24_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a_2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter_entail_wit_1_zero :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n = 0)),
  (IntArray.full arr n l )
|--
  “ (n = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n = 0) ”
  &&  (IntArray.full arr n l )
.

Definition bubble_sort_alter_entail_wit_2_normal :=
(
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n > 0)),
  (IntArray.full arr n l )
|--
  EX (a: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - 0 )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - 0 ))) /\ ((n - 0 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (IntArray.full arr n a )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n > 0)),
  TT && emp 
|--
  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - 0 ))) /\ ((n - 0 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (l) (0)) <= ((@Znth Z) (q) (l) (0)))) ”
  &&  “ (increasing ((@sublist Z) ((n - 0 )) (n) (l)) ) ”
  &&  “ (Permutation l l ) ”
  &&  emp
).

Definition bubble_sort_alter_entail_wit_2_normal_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n > 0)),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - 0 ))) /\ ((n - 0 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (l) (0)) <= ((@Znth Z) (q) (l) (0))))
.

Definition bubble_sort_alter_entail_wit_2_normal_split_goal_2 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n > 0)),
  (increasing ((@sublist Z) ((n - 0 )) (n) (l)) )
.

Definition bubble_sort_alter_entail_wit_2_normal_split_goal_3 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n > 0)),
  (Permutation l l )
.

Definition bubble_sort_alter_entail_wit_3_normal :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : (n >= 0)) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n > 0)),
  (IntArray.full arr n a )
|--
  EX (a_2: (@list Z)) ,
  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((n - 1 ) - i )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < 0)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (0) (a_2) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (IntArray.full arr n a_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : (n >= 0)) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n > 0)),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < 0)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (0) (a) (0)))) ”
  &&  emp
).

Definition bubble_sort_alter_entail_wit_3_normal_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : (n >= 0)) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n > 0)),
  forall (p : Z), (((0 <= p) /\ (p < 0)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (0) (a) (0))))
.

Definition bubble_sort_alter_entail_wit_4_1_normal :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n ((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))) )
|--
  EX (a_3: (@list Z)) ,
  “ (((@Zlength Z) (a_3)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_3 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_3)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_3) (0)) <= ((@Znth Z) (q) (a_3) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (a_3) (0)) <= ((@Znth Z) ((j + 1 )) (a_3) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (IntArray.full arr n a_3 )
) \/
(
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0)) <= ((@Znth Z) ((j + 1 )) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0)))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0)) <= ((@Znth Z) (q) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0)))) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))))) ) ”
  &&  “ (Permutation l ((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))))) = n) ”
  &&  emp
).

Definition bubble_sort_alter_entail_wit_4_1_normal_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0)) <= ((@Znth Z) ((j + 1 )) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0))))
.

Definition bubble_sort_alter_entail_wit_4_1_normal_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0)) <= ((@Znth Z) (q) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0))))
.

Definition bubble_sort_alter_entail_wit_4_1_normal_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (increasing ((@sublist Z) ((n - i_2 )) (n) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))))) )
.

Definition bubble_sort_alter_entail_wit_4_1_normal_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (Permutation l ((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))) )
.

Definition bubble_sort_alter_entail_wit_4_1_normal_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (((@Zlength Z) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))))) = n)
.

Definition bubble_sort_alter_entail_wit_4_2_normal :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) <= (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
|--
  EX (a_3: (@list Z)) ,
  “ (((@Zlength Z) (a_3)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_3 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_3)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_3) (0)) <= ((@Znth Z) (q) (a_3) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (a_3) (0)) <= ((@Znth Z) ((j + 1 )) (a_3) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (IntArray.full arr n a_3 )
) \/
(
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) <= (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) ((j + 1 )) (a_2) (0)))) ”
  &&  emp
).

Definition bubble_sort_alter_entail_wit_4_2_normal_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) <= (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) ((j + 1 )) (a_2) (0))))
.

Definition bubble_sort_alter_entail_wit_5_normal :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a_2 )
|--
  EX (a_3: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a_3)) = n) ”
  &&  “ (0 <= (i_2 + 1 )) ”
  &&  “ ((i_2 + 1 ) <= (n - 1 )) ”
  &&  “ (Permutation l a_3 ) ”
  &&  “ (increasing ((@sublist Z) ((n - (i_2 + 1 ) )) (n) (a_3)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - (i_2 + 1 ) ))) /\ ((n - (i_2 + 1 ) ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_3) (0)) <= ((@Znth Z) (q) (a_3) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (IntArray.full arr n a_3 )
  **  ((( &( "j" ) )) # Int  |->_)
) \/
(
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  TT && emp 
|--
  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - (i_2 + 1 ) ))) /\ ((n - (i_2 + 1 ) ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ (increasing ((@sublist Z) ((n - (i_2 + 1 ) )) (n) (a_2)) ) ”
  &&  emp
).

Definition bubble_sort_alter_entail_wit_5_normal_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - (i_2 + 1 ) ))) /\ ((n - (i_2 + 1 ) ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))
.

Definition bubble_sort_alter_entail_wit_5_normal_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  (increasing ((@sublist Z) ((n - (i_2 + 1 ) )) (n) (a_2)) )
.

Definition bubble_sort_alter_return_wit_1_zero :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (n = 0)) (PreH3 : (i = 0)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (n >= 0)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n = 0)),
  (IntArray.full arr n l )
|--
  EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  (IntArray.full arr n l1 )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (n = 0)) (PreH3 : (i = 0)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (n >= 0)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n = 0)),
  TT && emp 
|--
  “ (increasing l ) ”
  &&  “ (Permutation l l ) ”
  &&  emp
).

Definition bubble_sort_alter_return_wit_1_zero_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (n = 0)) (PreH3 : (i = 0)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (n >= 0)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n = 0)),
  (increasing l )
.

Definition bubble_sort_alter_return_wit_1_zero_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (n = 0)) (PreH3 : (i = 0)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (n >= 0)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n = 0)),
  (Permutation l l )
.

Definition bubble_sort_alter_return_wit_2_normal :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : (n >= 0)) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n > 0)),
  (IntArray.full arr n a )
|--
  EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  (IntArray.full arr n l1 )
) \/
(
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : (n >= 0)) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n > 0)),
  TT && emp 
|--
  “ (increasing a ) ”
  &&  emp
).

Definition bubble_sort_alter_return_wit_2_normal_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : (n >= 0)) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n > 0)),
  (increasing a )
.

Definition bubble_sort_alter_partial_solve_wit_1_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  (IntArray.full arr n a_2 )
|--
  “ (j < ((n - 1 ) - i_2 )) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth j a_2 0))
  **  (IntArray.missing_i arr j 0 n a_2 )
.

Definition bubble_sort_alter_partial_solve_wit_2_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  (IntArray.full arr n a_2 )
|--
  “ (j < ((n - 1 ) - i_2 )) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (((arr + ((j + 1 ) * sizeof(INT)))) # Int  |-> (Znth (j + 1 ) a_2 0))
  **  (IntArray.missing_i arr (j + 1 ) 0 n a_2 )
.

Definition bubble_sort_alter_partial_solve_wit_3_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
|--
  “ ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0)) ”
  &&  “ (j < ((n - 1 ) - i_2 )) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth j a_2 0))
  **  (IntArray.missing_i arr j 0 n a_2 )
.

Definition bubble_sort_alter_partial_solve_wit_4_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
|--
  “ ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0)) ”
  &&  “ (j < ((n - 1 ) - i_2 )) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (((arr + ((j + 1 ) * sizeof(INT)))) # Int  |-> (Znth (j + 1 ) a_2 0))
  **  (IntArray.missing_i arr (j + 1 ) 0 n a_2 )
.

Definition bubble_sort_alter_partial_solve_wit_5_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
|--
  “ ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0)) ”
  &&  “ (j < ((n - 1 ) - i_2 )) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i arr j 0 n a_2 )
.

Definition bubble_sort_alter_partial_solve_wit_6_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)) )
|--
  “ ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0)) ”
  &&  “ (j < ((n - 1 ) - i_2 )) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (((arr + ((j + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i arr (j + 1 ) 0 n ((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)) )
.

(*----- Function bubble_sort_alter1 -----*)

Definition bubble_sort_alter1_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ ((False \/ (True /\ (n = 0))) \/ (True /\ (n > 0))) ”
.

Definition bubble_sort_alter1_safety_wit_2_zero :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n = 0)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bubble_sort_alter1_safety_wit_3_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n > 0)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bubble_sort_alter1_safety_wit_4_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i <= (n - 1 ))) (PreH5 : (Permutation l a )) (PreH6 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH7 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH8 : (n >= 0)) (PreH9 : (n <= 100000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n a )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition bubble_sort_alter1_safety_wit_5_zero :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z)  (PreH1 : (n = 0)) (PreH2 : (i = 0)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n >= 0)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (n = 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition bubble_sort_alter1_safety_wit_6_zero :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z)  (PreH1 : (n = 0)) (PreH2 : (i = 0)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n >= 0)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (n = 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter1_safety_wit_7_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (((@Zlength Z) (a)) = n)) (PreH3 : (0 <= i)) (PreH4 : (i <= (n - 1 ))) (PreH5 : (Permutation l a )) (PreH6 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH7 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH8 : (n >= 0)) (PreH9 : (n <= 100000)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n a )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter1_safety_wit_8_zero :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (n = 0)) (PreH3 : (i = 0)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (n >= 0)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n = 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ False ”
.

Definition bubble_sort_alter1_safety_wit_9_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : (n >= 0)) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n a )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bubble_sort_alter1_safety_wit_10_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (((@Zlength Z) (a_2)) = n)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 < (n - 1 ))) (PreH4 : (0 <= j)) (PreH5 : (j <= ((n - 1 ) - i_2 ))) (PreH6 : (Permutation l a_2 )) (PreH7 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH10 : (i < (n - 1 ))) (PreH11 : (1 <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (0 <= i)) (PreH14 : (i <= (n - 1 ))) (PreH15 : (Permutation l a )) (PreH16 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH17 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH18 : (n >= 0)) (PreH19 : (n <= 100000)) (PreH20 : (((@Zlength Z) (l)) = n)) (PreH21 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a_2 )
|--
  “ (((n - 1 ) - i_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n - 1 ) - i_2 )) ”
.

Definition bubble_sort_alter1_safety_wit_11_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (((@Zlength Z) (a_2)) = n)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 < (n - 1 ))) (PreH4 : (0 <= j)) (PreH5 : (j <= ((n - 1 ) - i_2 ))) (PreH6 : (Permutation l a_2 )) (PreH7 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH10 : (i < (n - 1 ))) (PreH11 : (1 <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (0 <= i)) (PreH14 : (i <= (n - 1 ))) (PreH15 : (Permutation l a )) (PreH16 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH17 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH18 : (n >= 0)) (PreH19 : (n <= 100000)) (PreH20 : (((@Zlength Z) (l)) = n)) (PreH21 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a_2 )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition bubble_sort_alter1_safety_wit_12_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (((@Zlength Z) (a_2)) = n)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 < (n - 1 ))) (PreH4 : (0 <= j)) (PreH5 : (j <= ((n - 1 ) - i_2 ))) (PreH6 : (Permutation l a_2 )) (PreH7 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH10 : (i < (n - 1 ))) (PreH11 : (1 <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (0 <= i)) (PreH14 : (i <= (n - 1 ))) (PreH15 : (Permutation l a )) (PreH16 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH17 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH18 : (n >= 0)) (PreH19 : (n <= 100000)) (PreH20 : (((@Zlength Z) (l)) = n)) (PreH21 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a_2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter1_safety_wit_13_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  (IntArray.full arr n a_2 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition bubble_sort_alter1_safety_wit_14_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  (IntArray.full arr n a_2 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter1_safety_wit_15_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j a_2 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition bubble_sort_alter1_safety_wit_16_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j a_2 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter1_safety_wit_17_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)) )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j a_2 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition bubble_sort_alter1_safety_wit_18_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)) )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j a_2 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter1_safety_wit_19_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n ((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition bubble_sort_alter1_safety_wit_20_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n ((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter1_safety_wit_21_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) <= (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition bubble_sort_alter1_safety_wit_22_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) <= (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter1_safety_wit_23_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a_2 )
|--
  “ ((i_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i_2 + 1 )) ”
.

Definition bubble_sort_alter1_safety_wit_24_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a_2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_sort_alter1_entail_wit_1_zero :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n = 0)),
  (IntArray.full arr n l )
|--
  “ (n = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n = 0) ”
  &&  (IntArray.full arr n l )
.

Definition bubble_sort_alter1_entail_wit_2_normal :=
(
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n > 0)),
  (IntArray.full arr n l )
|--
  EX (a: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - 0 )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - 0 ))) /\ ((n - 0 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (IntArray.full arr n a )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n > 0)),
  TT && emp 
|--
  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - 0 ))) /\ ((n - 0 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (l) (0)) <= ((@Znth Z) (q) (l) (0)))) ”
  &&  “ (increasing ((@sublist Z) ((n - 0 )) (n) (l)) ) ”
  &&  “ (Permutation l l ) ”
  &&  emp
).

Definition bubble_sort_alter1_entail_wit_2_normal_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n > 0)),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - 0 ))) /\ ((n - 0 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (l) (0)) <= ((@Znth Z) (q) (l) (0))))
.

Definition bubble_sort_alter1_entail_wit_2_normal_split_goal_2 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n > 0)),
  (increasing ((@sublist Z) ((n - 0 )) (n) (l)) )
.

Definition bubble_sort_alter1_entail_wit_2_normal_split_goal_3 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (n > 0)),
  (Permutation l l )
.

Definition bubble_sort_alter1_entail_wit_3_normal :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : (n >= 0)) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n > 0)),
  (IntArray.full arr n a )
|--
  EX (a_2: (@list Z)) ,
  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((n - 1 ) - i )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < 0)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (0) (a_2) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (IntArray.full arr n a_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : (n >= 0)) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n > 0)),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < 0)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (0) (a) (0)))) ”
  &&  emp
).

Definition bubble_sort_alter1_entail_wit_3_normal_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : (n >= 0)) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n > 0)),
  forall (p : Z), (((0 <= p) /\ (p < 0)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (0) (a) (0))))
.

Definition bubble_sort_alter1_entail_wit_4_1_normal :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n ((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))) )
|--
  EX (a_3: (@list Z)) ,
  “ (((@Zlength Z) (a_3)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_3 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_3)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_3) (0)) <= ((@Znth Z) (q) (a_3) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (a_3) (0)) <= ((@Znth Z) ((j + 1 )) (a_3) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (IntArray.full arr n a_3 )
) \/
(
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0)) <= ((@Znth Z) ((j + 1 )) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0)))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0)) <= ((@Znth Z) (q) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0)))) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))))) ) ”
  &&  “ (Permutation l ((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))))) = n) ”
  &&  emp
).

Definition bubble_sort_alter1_entail_wit_4_1_normal_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0)) <= ((@Znth Z) ((j + 1 )) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0))))
.

Definition bubble_sort_alter1_entail_wit_4_1_normal_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0)) <= ((@Znth Z) (q) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2))))) (0))))
.

Definition bubble_sort_alter1_entail_wit_4_1_normal_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (increasing ((@sublist Z) ((n - i_2 )) (n) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))))) )
.

Definition bubble_sort_alter1_entail_wit_4_1_normal_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (Permutation l ((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))) )
.

Definition bubble_sort_alter1_entail_wit_4_1_normal_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (((@Zlength Z) (((@replace_Znth Z) ((j + 1 )) ((Znth j a_2 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)))))) = n)
.

Definition bubble_sort_alter1_entail_wit_4_2_normal :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) <= (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
|--
  EX (a_3: (@list Z)) ,
  “ (((@Zlength Z) (a_3)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_3 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_3)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_3) (0)) <= ((@Znth Z) (q) (a_3) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (a_3) (0)) <= ((@Znth Z) ((j + 1 )) (a_3) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (IntArray.full arr n a_3 )
) \/
(
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) <= (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) ((j + 1 )) (a_2) (0)))) ”
  &&  emp
).

Definition bubble_sort_alter1_entail_wit_4_2_normal_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) <= (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  forall (p : Z), (((0 <= p) /\ (p < (j + 1 ))) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) ((j + 1 )) (a_2) (0))))
.

Definition bubble_sort_alter1_entail_wit_5_normal :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n a_2 )
|--
  EX (a_3: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a_3)) = n) ”
  &&  “ (0 <= (i_2 + 1 )) ”
  &&  “ ((i_2 + 1 ) <= (n - 1 )) ”
  &&  “ (Permutation l a_3 ) ”
  &&  “ (increasing ((@sublist Z) ((n - (i_2 + 1 ) )) (n) (a_3)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - (i_2 + 1 ) ))) /\ ((n - (i_2 + 1 ) ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_3) (0)) <= ((@Znth Z) (q) (a_3) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (IntArray.full arr n a_3 )
  **  ((( &( "j" ) )) # Int  |->_)
) \/
(
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  TT && emp 
|--
  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - (i_2 + 1 ) ))) /\ ((n - (i_2 + 1 ) ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ (increasing ((@sublist Z) ((n - (i_2 + 1 ) )) (n) (a_2)) ) ”
  &&  emp
).

Definition bubble_sort_alter1_entail_wit_5_normal_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - (i_2 + 1 ) ))) /\ ((n - (i_2 + 1 ) ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))
.

Definition bubble_sort_alter1_entail_wit_5_normal_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  (increasing ((@sublist Z) ((n - (i_2 + 1 ) )) (n) (a_2)) )
.

Definition bubble_sort_alter1_return_wit_1_zero :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (n = 0)) (PreH3 : (i = 0)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (n >= 0)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n = 0)),
  (IntArray.full arr n l )
|--
  EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  (IntArray.full arr n l1 )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (n = 0)) (PreH3 : (i = 0)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (n >= 0)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n = 0)),
  TT && emp 
|--
  “ (increasing l ) ”
  &&  “ (Permutation l l ) ”
  &&  emp
).

Definition bubble_sort_alter1_return_wit_1_zero_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (n = 0)) (PreH3 : (i = 0)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (n >= 0)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n = 0)),
  (increasing l )
.

Definition bubble_sort_alter1_return_wit_1_zero_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (n = 0)) (PreH3 : (i = 0)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (n >= 0)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n = 0)),
  (Permutation l l )
.

Definition bubble_sort_alter1_return_wit_2_normal :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : (n >= 0)) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n > 0)),
  (IntArray.full arr n a )
|--
  EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  (IntArray.full arr n l1 )
) \/
(
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : (n >= 0)) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n > 0)),
  TT && emp 
|--
  “ (increasing a ) ”
  &&  emp
).

Definition bubble_sort_alter1_return_wit_2_normal_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Z) (a)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH9 : (n >= 0)) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : (n > 0)),
  (increasing a )
.

Definition bubble_sort_alter1_partial_solve_wit_1_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  (IntArray.full arr n a_2 )
|--
  “ (j < ((n - 1 ) - i_2 )) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth j a_2 0))
  **  (IntArray.missing_i arr j 0 n a_2 )
.

Definition bubble_sort_alter1_partial_solve_wit_2_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - i_2 ))) (PreH2 : (((@Zlength Z) (a_2)) = n)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < (n - 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= ((n - 1 ) - i_2 ))) (PreH7 : (Permutation l a_2 )) (PreH8 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH11 : (i < (n - 1 ))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (Permutation l a )) (PreH17 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH19 : (n >= 0)) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Z) (l)) = n)) (PreH22 : (n > 0)),
  (IntArray.full arr n a_2 )
|--
  “ (j < ((n - 1 ) - i_2 )) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (((arr + ((j + 1 ) * sizeof(INT)))) # Int  |-> (Znth (j + 1 ) a_2 0))
  **  (IntArray.missing_i arr (j + 1 ) 0 n a_2 )
.

Definition bubble_sort_alter1_partial_solve_wit_3_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
|--
  “ ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0)) ”
  &&  “ (j < ((n - 1 ) - i_2 )) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth j a_2 0))
  **  (IntArray.missing_i arr j 0 n a_2 )
.

Definition bubble_sort_alter1_partial_solve_wit_4_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
|--
  “ ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0)) ”
  &&  “ (j < ((n - 1 ) - i_2 )) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (((arr + ((j + 1 ) * sizeof(INT)))) # Int  |-> (Znth (j + 1 ) a_2 0))
  **  (IntArray.missing_i arr (j + 1 ) 0 n a_2 )
.

Definition bubble_sort_alter1_partial_solve_wit_5_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n a_2 )
|--
  “ ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0)) ”
  &&  “ (j < ((n - 1 ) - i_2 )) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i arr j 0 n a_2 )
.

Definition bubble_sort_alter1_partial_solve_wit_6_normal :=
forall (l: (@list Z)) (arr: Z) (n: Z) (a: (@list Z)) (i: Z) (a_2: (@list Z)) (i_2: Z) (j: Z)  (PreH1 : ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0))) (PreH2 : (j < ((n - 1 ) - i_2 ))) (PreH3 : (((@Zlength Z) (a_2)) = n)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 < (n - 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= ((n - 1 ) - i_2 ))) (PreH8 : (Permutation l a_2 )) (PreH9 : (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0))))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0))))) (PreH12 : (i < (n - 1 ))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Z) (a)) = n)) (PreH15 : (0 <= i)) (PreH16 : (i <= (n - 1 ))) (PreH17 : (Permutation l a )) (PreH18 : (increasing ((@sublist Z) ((n - i )) (n) (a)) )) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0))))) (PreH20 : (n >= 0)) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Z) (l)) = n)) (PreH23 : (n > 0)),
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)) )
|--
  “ ((Znth j a_2 0) > (Znth (j + 1 ) a_2 0)) ”
  &&  “ (j < ((n - 1 ) - i_2 )) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - i_2 )) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) ((n - i_2 )) (n) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i_2 ))) /\ ((n - i_2 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (q) (a_2) (0)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < j)) -> (((@Znth Z) (p) (a_2) (0)) <= ((@Znth Z) (j) (a_2) (0)))) ”
  &&  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) ((n - i )) (n) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (n - i ))) /\ ((n - i ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (a) (0)) <= ((@Znth Z) (q) (a) (0)))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n > 0) ”
  &&  (((arr + ((j + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i arr (j + 1 ) 0 n ((@replace_Znth Z) (j) ((Znth (j + 1 ) a_2 0)) (a_2)) )
.

Module Type VC_Correct.


Axiom proof_of_bubble_sort_safety_wit_1 : bubble_sort_safety_wit_1.
Axiom proof_of_bubble_sort_safety_wit_2 : bubble_sort_safety_wit_2.
Axiom proof_of_bubble_sort_safety_wit_3 : bubble_sort_safety_wit_3.
Axiom proof_of_bubble_sort_safety_wit_4 : bubble_sort_safety_wit_4.
Axiom proof_of_bubble_sort_safety_wit_5 : bubble_sort_safety_wit_5.
Axiom proof_of_bubble_sort_safety_wit_6 : bubble_sort_safety_wit_6.
Axiom proof_of_bubble_sort_safety_wit_7 : bubble_sort_safety_wit_7.
Axiom proof_of_bubble_sort_safety_wit_8 : bubble_sort_safety_wit_8.
Axiom proof_of_bubble_sort_safety_wit_9 : bubble_sort_safety_wit_9.
Axiom proof_of_bubble_sort_safety_wit_10 : bubble_sort_safety_wit_10.
Axiom proof_of_bubble_sort_safety_wit_11 : bubble_sort_safety_wit_11.
Axiom proof_of_bubble_sort_safety_wit_12 : bubble_sort_safety_wit_12.
Axiom proof_of_bubble_sort_safety_wit_13 : bubble_sort_safety_wit_13.
Axiom proof_of_bubble_sort_safety_wit_14 : bubble_sort_safety_wit_14.
Axiom proof_of_bubble_sort_safety_wit_15 : bubble_sort_safety_wit_15.
Axiom proof_of_bubble_sort_safety_wit_16 : bubble_sort_safety_wit_16.
Axiom proof_of_bubble_sort_safety_wit_17 : bubble_sort_safety_wit_17.
Axiom proof_of_bubble_sort_safety_wit_18 : bubble_sort_safety_wit_18.
Axiom proof_of_bubble_sort_safety_wit_19 : bubble_sort_safety_wit_19.
Axiom proof_of_bubble_sort_safety_wit_20 : bubble_sort_safety_wit_20.
Axiom proof_of_bubble_sort_safety_wit_21 : bubble_sort_safety_wit_21.
Axiom proof_of_bubble_sort_safety_wit_22 : bubble_sort_safety_wit_22.
Axiom proof_of_bubble_sort_entail_wit_1 : bubble_sort_entail_wit_1.
Axiom proof_of_bubble_sort_entail_wit_2 : bubble_sort_entail_wit_2.
Axiom proof_of_bubble_sort_entail_wit_3_1 : bubble_sort_entail_wit_3_1.
Axiom proof_of_bubble_sort_entail_wit_3_2 : bubble_sort_entail_wit_3_2.
Axiom proof_of_bubble_sort_entail_wit_4 : bubble_sort_entail_wit_4.
Axiom proof_of_bubble_sort_return_wit_1 : bubble_sort_return_wit_1.
Axiom proof_of_bubble_sort_return_wit_2 : bubble_sort_return_wit_2.
Axiom proof_of_bubble_sort_partial_solve_wit_1 : bubble_sort_partial_solve_wit_1.
Axiom proof_of_bubble_sort_partial_solve_wit_2 : bubble_sort_partial_solve_wit_2.
Axiom proof_of_bubble_sort_partial_solve_wit_3 : bubble_sort_partial_solve_wit_3.
Axiom proof_of_bubble_sort_partial_solve_wit_4 : bubble_sort_partial_solve_wit_4.
Axiom proof_of_bubble_sort_partial_solve_wit_5 : bubble_sort_partial_solve_wit_5.
Axiom proof_of_bubble_sort_partial_solve_wit_6 : bubble_sort_partial_solve_wit_6.
Axiom proof_of_bubble_sort_alter_safety_wit_1 : bubble_sort_alter_safety_wit_1.
Axiom proof_of_bubble_sort_alter_safety_wit_2_zero : bubble_sort_alter_safety_wit_2_zero.
Axiom proof_of_bubble_sort_alter_safety_wit_3_normal : bubble_sort_alter_safety_wit_3_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_4_normal : bubble_sort_alter_safety_wit_4_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_5_zero : bubble_sort_alter_safety_wit_5_zero.
Axiom proof_of_bubble_sort_alter_safety_wit_6_zero : bubble_sort_alter_safety_wit_6_zero.
Axiom proof_of_bubble_sort_alter_safety_wit_7_normal : bubble_sort_alter_safety_wit_7_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_8_zero : bubble_sort_alter_safety_wit_8_zero.
Axiom proof_of_bubble_sort_alter_safety_wit_9_normal : bubble_sort_alter_safety_wit_9_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_10_normal : bubble_sort_alter_safety_wit_10_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_11_normal : bubble_sort_alter_safety_wit_11_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_12_normal : bubble_sort_alter_safety_wit_12_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_13_normal : bubble_sort_alter_safety_wit_13_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_14_normal : bubble_sort_alter_safety_wit_14_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_15_normal : bubble_sort_alter_safety_wit_15_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_16_normal : bubble_sort_alter_safety_wit_16_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_17_normal : bubble_sort_alter_safety_wit_17_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_18_normal : bubble_sort_alter_safety_wit_18_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_19_normal : bubble_sort_alter_safety_wit_19_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_20_normal : bubble_sort_alter_safety_wit_20_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_21_normal : bubble_sort_alter_safety_wit_21_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_22_normal : bubble_sort_alter_safety_wit_22_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_23_normal : bubble_sort_alter_safety_wit_23_normal.
Axiom proof_of_bubble_sort_alter_safety_wit_24_normal : bubble_sort_alter_safety_wit_24_normal.
Axiom proof_of_bubble_sort_alter_entail_wit_1_zero : bubble_sort_alter_entail_wit_1_zero.
Axiom proof_of_bubble_sort_alter_entail_wit_2_normal : bubble_sort_alter_entail_wit_2_normal.
Axiom proof_of_bubble_sort_alter_entail_wit_3_normal : bubble_sort_alter_entail_wit_3_normal.
Axiom proof_of_bubble_sort_alter_entail_wit_4_1_normal : bubble_sort_alter_entail_wit_4_1_normal.
Axiom proof_of_bubble_sort_alter_entail_wit_4_2_normal : bubble_sort_alter_entail_wit_4_2_normal.
Axiom proof_of_bubble_sort_alter_entail_wit_5_normal : bubble_sort_alter_entail_wit_5_normal.
Axiom proof_of_bubble_sort_alter_return_wit_1_zero : bubble_sort_alter_return_wit_1_zero.
Axiom proof_of_bubble_sort_alter_return_wit_2_normal : bubble_sort_alter_return_wit_2_normal.
Axiom proof_of_bubble_sort_alter_partial_solve_wit_1_normal : bubble_sort_alter_partial_solve_wit_1_normal.
Axiom proof_of_bubble_sort_alter_partial_solve_wit_2_normal : bubble_sort_alter_partial_solve_wit_2_normal.
Axiom proof_of_bubble_sort_alter_partial_solve_wit_3_normal : bubble_sort_alter_partial_solve_wit_3_normal.
Axiom proof_of_bubble_sort_alter_partial_solve_wit_4_normal : bubble_sort_alter_partial_solve_wit_4_normal.
Axiom proof_of_bubble_sort_alter_partial_solve_wit_5_normal : bubble_sort_alter_partial_solve_wit_5_normal.
Axiom proof_of_bubble_sort_alter_partial_solve_wit_6_normal : bubble_sort_alter_partial_solve_wit_6_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_1 : bubble_sort_alter1_safety_wit_1.
Axiom proof_of_bubble_sort_alter1_safety_wit_2_zero : bubble_sort_alter1_safety_wit_2_zero.
Axiom proof_of_bubble_sort_alter1_safety_wit_3_normal : bubble_sort_alter1_safety_wit_3_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_4_normal : bubble_sort_alter1_safety_wit_4_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_5_zero : bubble_sort_alter1_safety_wit_5_zero.
Axiom proof_of_bubble_sort_alter1_safety_wit_6_zero : bubble_sort_alter1_safety_wit_6_zero.
Axiom proof_of_bubble_sort_alter1_safety_wit_7_normal : bubble_sort_alter1_safety_wit_7_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_8_zero : bubble_sort_alter1_safety_wit_8_zero.
Axiom proof_of_bubble_sort_alter1_safety_wit_9_normal : bubble_sort_alter1_safety_wit_9_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_10_normal : bubble_sort_alter1_safety_wit_10_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_11_normal : bubble_sort_alter1_safety_wit_11_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_12_normal : bubble_sort_alter1_safety_wit_12_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_13_normal : bubble_sort_alter1_safety_wit_13_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_14_normal : bubble_sort_alter1_safety_wit_14_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_15_normal : bubble_sort_alter1_safety_wit_15_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_16_normal : bubble_sort_alter1_safety_wit_16_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_17_normal : bubble_sort_alter1_safety_wit_17_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_18_normal : bubble_sort_alter1_safety_wit_18_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_19_normal : bubble_sort_alter1_safety_wit_19_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_20_normal : bubble_sort_alter1_safety_wit_20_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_21_normal : bubble_sort_alter1_safety_wit_21_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_22_normal : bubble_sort_alter1_safety_wit_22_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_23_normal : bubble_sort_alter1_safety_wit_23_normal.
Axiom proof_of_bubble_sort_alter1_safety_wit_24_normal : bubble_sort_alter1_safety_wit_24_normal.
Axiom proof_of_bubble_sort_alter1_entail_wit_1_zero : bubble_sort_alter1_entail_wit_1_zero.
Axiom proof_of_bubble_sort_alter1_entail_wit_2_normal : bubble_sort_alter1_entail_wit_2_normal.
Axiom proof_of_bubble_sort_alter1_entail_wit_3_normal : bubble_sort_alter1_entail_wit_3_normal.
Axiom proof_of_bubble_sort_alter1_entail_wit_4_1_normal : bubble_sort_alter1_entail_wit_4_1_normal.
Axiom proof_of_bubble_sort_alter1_entail_wit_4_2_normal : bubble_sort_alter1_entail_wit_4_2_normal.
Axiom proof_of_bubble_sort_alter1_entail_wit_5_normal : bubble_sort_alter1_entail_wit_5_normal.
Axiom proof_of_bubble_sort_alter1_return_wit_1_zero : bubble_sort_alter1_return_wit_1_zero.
Axiom proof_of_bubble_sort_alter1_return_wit_2_normal : bubble_sort_alter1_return_wit_2_normal.
Axiom proof_of_bubble_sort_alter1_partial_solve_wit_1_normal : bubble_sort_alter1_partial_solve_wit_1_normal.
Axiom proof_of_bubble_sort_alter1_partial_solve_wit_2_normal : bubble_sort_alter1_partial_solve_wit_2_normal.
Axiom proof_of_bubble_sort_alter1_partial_solve_wit_3_normal : bubble_sort_alter1_partial_solve_wit_3_normal.
Axiom proof_of_bubble_sort_alter1_partial_solve_wit_4_normal : bubble_sort_alter1_partial_solve_wit_4_normal.
Axiom proof_of_bubble_sort_alter1_partial_solve_wit_5_normal : bubble_sort_alter1_partial_solve_wit_5_normal.
Axiom proof_of_bubble_sort_alter1_partial_solve_wit_6_normal : bubble_sort_alter1_partial_solve_wit_6_normal.

End VC_Correct.
