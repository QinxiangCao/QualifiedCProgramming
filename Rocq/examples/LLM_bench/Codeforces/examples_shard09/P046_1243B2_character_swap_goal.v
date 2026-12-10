From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (source: (@list Z)),
ALL (target: (@list Z)),
HoareFun ([ * i8;  * i8; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as s), ((_ as t), ((_ as n), ((_ as oi), (_ as oj))))) =>
  (“ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i source 0)) /\ ((Znth i source 0) <= 122))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i target 0)) /\ ((Znth i target 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )))
  (fun '((_ as s), ((_ as t), ((_ as n), ((_ as oi), (_ as oj))))) retval =>
(orp
  (EX (out: (@option (@list (Z * Z))))  (ops: (@list (Z * Z)))  (is: (@list Z))  (js: (@list Z)) ,
  “ (Spec source target out ) ”
  &&  “ (out = ((@Some (@list (Z * Z))) (ops))) ”
  &&  “ (retval = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= (2 * n )) ”
  &&  “ (((@Zlength Z) (is)) = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength Z) (js)) = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength (Z * Z)) (ops)))) -> (((Znth q is 0) = (((@fst Z Z) ((Znth q ops inhabitant))) + 1 )) /\ ((Znth q js 0) = (((@snd Z Z) ((Znth q ops inhabitant))) + 1 )))) ”
  &&  (CharArray.full_shape s n )
  **  (CharArray.full_shape t n )
  **  (IntArray.full oi ((@Zlength (Z * Z)) (ops)) is )
  **  (IntArray.undef_seg oi ((@Zlength (Z * Z)) (ops)) (2 * n ) )
  **  (IntArray.full oj ((@Zlength (Z * Z)) (ops)) js )
  **  (IntArray.undef_seg oj ((@Zlength (Z * Z)) (ops)) (2 * n ) ))
  (EX (out_2: (@option (@list (Z * Z))))  (oi_cells: (@list (@option Z)))  (oj_cells: (@list (@option Z))) ,
  “ (Spec source target out_2 ) ”
  &&  “ (out_2 = (@None (@list (Z * Z)))) ”
  &&  “ (retval = (-1)) ”
  &&  (CharArray.full_shape s n )
  **  (CharArray.full_shape t n )
  **  (IntArray.mixed_full oi (2 * n ) oi_cells )
  **  (IntArray.mixed_full oj (2 * n ) oj_cells ))))
  F.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z)  (PreH1 : (Pre source target )) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i source 0)) /\ ((Znth i source 0) <= 122)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i target 0)) /\ ((Znth i target 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (source)))) (PreH7 : (((@Zlength Z) (target)) = n)),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ( &( "cnt" ) ) 26 ((@repeat_Z Z) (0) (26)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (((Znth i source 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i source 0) - 97 )) ”
.

Definition solver_safety_wit_3 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_4 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) ”
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) ”
).

Definition solver_safety_wit_4_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_4_split_goal_2 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ ((INT_MIN) <= ((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (CharArray.full t n target )
  **  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (((Znth i target 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i target 0) - 97 )) ”
.

Definition solver_safety_wit_7 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (CharArray.full t n target )
  **  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_8 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full t n target )
  **  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (((Znth ((Znth i target 0) - 97 ) ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((Znth i target 0) - 97 ) ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) 0) + 1 )) ”
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full t n target )
  **  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (((Znth ((Znth i target 0) - 97 ) ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((Znth i target 0) - 97 ) ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) 0) + 1 )) ”
).

Definition solver_safety_wit_8_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full t n target )
  **  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (((Znth ((Znth i target 0) - 97 ) ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) 0) + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_8_split_goal_2 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full t n target )
  **  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ ((INT_MIN) <= ((Znth ((Znth i target 0) - 97 ) ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) 0) + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full t n target )
  **  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i target 0) - 97 )) (((Znth ((Znth i target 0) - 97 ) ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) 0) + 1 )) (((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)))) )
  **  (CharArray.full t n target )
  **  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i target 0) - 97 )) (((Znth ((Znth i target 0) - 97 ) ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) 0) + 1 )) (((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)))) )
  **  (CharArray.full t n target )
  **  (CharArray.full s n source )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_13 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (Pre source target )) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (source)))) (PreH7 : (((@Zlength Z) (target)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c <= 26)) (PreH10 : (CountedPrefix source target n counts )) (PreH11 : (CountsEvenBefore counts c )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition solver_safety_wit_14 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (c < 26)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts )) (PreH12 : (CountsEvenBefore counts c )),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (((Znth c counts 0) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_15 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (c < 26)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts )) (PreH12 : (CountsEvenBefore counts c )),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_16 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (Pre source target )) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (n = ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (target)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c < 26)) (PreH8 : (CountedPrefix source target n counts )) (PreH9 : (CombinedOddAt source target c )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_17 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (Pre source target )) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (n = ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (target)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c < 26)) (PreH8 : (CountedPrefix source target n counts )) (PreH9 : (CombinedOddAt source target c )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (c < 26)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts )) (PreH12 : (CountsEvenBefore counts c )) (PreH13 : (((Znth c counts 0) % ( 2 ) ) = 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (c < 26)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts )) (PreH12 : (CountsEvenBefore counts c )) (PreH13 : (((Znth c counts 0) % ( 2 ) ) = 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z))  (PreH1 : (Pre source target )) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (source)))) (PreH7 : (((@Zlength Z) (target)) = n)) (PreH8 : (CountedPrefix source target n counts )) (PreH9 : (CombinedEven source target )),
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_21 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z))  (PreH1 : (Pre source target )) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (source)))) (PreH7 : (((@Zlength Z) (target)) = n)) (PreH8 : (CountedPrefix source target n counts )) (PreH9 : (CombinedEven source target )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_22 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (m: Z)  (PreH1 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH2 : (i < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= m)) (PreH13 : (m <= (2 * i ))) (PreH14 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH15 : (OperationLists ops is js )) (PreH16 : (RepairState source target ss tt i ops )),
  ((( &( "j" ) )) # Int  |->_)
  **  (CharArray.full t n tt )
  **  (CharArray.full s n ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (m: Z)  (PreH1 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH2 : (i < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= m)) (PreH13 : (m <= (2 * i ))) (PreH14 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH15 : (OperationLists ops is js )) (PreH16 : (RepairState source target ss tt i ops )),
  ((( &( "j" ) )) # Int  |->_)
  **  (CharArray.full t n tt )
  **  (CharArray.full s n ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : ((Znth j ss 0) <> (Znth i ss 0))) (PreH2 : (j < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH16 : (0 <= m)) (PreH17 : (m <= (2 * i ))) (PreH18 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH19 : (OperationLists ops is js )) (PreH20 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_25 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : ((Znth j ss 0) <> (Znth i ss 0))) (PreH2 : (j < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH16 : (0 <= m)) (PreH17 : (m <= (2 * i ))) (PreH18 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH19 : (OperationLists ops is js )) (PreH20 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_26 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH16 : (0 <= m)) (PreH17 : (m <= (2 * i ))) (PreH18 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH19 : (OperationLists ops is js )) (PreH20 : (RepairState source target ss tt i ops )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_27 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j >= n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_28 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ss 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_29 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ss 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_30 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ss 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_31 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ss 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_32 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((i + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ss 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((m + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + 1 )) ”
.

Definition solver_safety_wit_33 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((i + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ss 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_34 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH16 : (0 <= m)) (PreH17 : (m <= (2 * i ))) (PreH18 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH19 : (OperationLists ops is js )) (PreH20 : (RepairState source target ss tt i ops )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_35 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH16 : (0 <= m)) (PreH17 : (m <= (2 * i ))) (PreH18 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH19 : (OperationLists ops is js )) (PreH20 : (RepairState source target ss tt i ops )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_36 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : ((Znth j tt 0) <> (Znth i ss 0))) (PreH2 : (j < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH16 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_37 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : ((Znth j tt 0) <> (Znth i ss 0))) (PreH2 : (j < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH16 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_38 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH16 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_39 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j >= n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_40 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH16 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_41 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH16 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_42 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ss 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_43 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ss 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_44 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ss 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_45 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ss 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_46 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ss 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((m + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + 1 )) ”
.

Definition solver_safety_wit_47 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ss 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_48 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) )
  **  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_49 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) )
  **  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_50 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (IntArray.full oi ((m + 1 ) + 1 ) ((@app Z) (((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi ((m + 1 ) + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) )
  **  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_51 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (IntArray.full oi ((m + 1 ) + 1 ) ((@app Z) (((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi ((m + 1 ) + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) )
  **  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_52 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (IntArray.full oj ((m + 1 ) + 1 ) ((@app Z) (((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((i + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj ((m + 1 ) + 1 ) (2 * n ) )
  **  (IntArray.full oi ((m + 1 ) + 1 ) ((@app Z) (((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi ((m + 1 ) + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (((m + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((m + 1 ) + 1 )) ”
.

Definition solver_safety_wit_53 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (IntArray.full oj ((m + 1 ) + 1 ) ((@app Z) (((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((i + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj ((m + 1 ) + 1 ) (2 * n ) )
  **  (IntArray.full oi ((m + 1 ) + 1 ) ((@app Z) (((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi ((m + 1 ) + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_54 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (IntArray.full oj ((m + 1 ) + 1 ) ((@app Z) (((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((i + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj ((m + 1 ) + 1 ) (2 * n ) )
  **  (IntArray.full oi ((m + 1 ) + 1 ) ((@app Z) (((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi ((m + 1 ) + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> ((m + 1 ) + 1 ))
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_55 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (IntArray.full oj ((m + 1 ) + 1 ) ((@app Z) (((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((i + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj ((m + 1 ) + 1 ) (2 * n ) )
  **  (IntArray.full oi ((m + 1 ) + 1 ) ((@app Z) (((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi ((m + 1 ) + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> ((m + 1 ) + 1 ))
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_56 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (m: Z)  (PreH1 : ((Znth i ss 0) = (Znth i tt 0))) (PreH2 : (i < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= m)) (PreH13 : (m <= (2 * i ))) (PreH14 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH15 : (OperationLists ops is js )) (PreH16 : (RepairState source target ss tt i ops )),
  (CharArray.full t n tt )
  **  (CharArray.full s n ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_57 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (m: Z)  (PreH1 : ((Znth i ss 0) = (Znth i tt 0))) (PreH2 : (i < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= m)) (PreH13 : (m <= (2 * i ))) (PreH14 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH15 : (OperationLists ops is js )) (PreH16 : (RepairState source target ss tt i ops )),
  (CharArray.full t n tt )
  **  (CharArray.full s n ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_58 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((i + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_59 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((i + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "oi" ) )) # Ptr  |-> oi)
  **  ((( &( "oj" ) )) # Ptr  |-> oj)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z)  (PreH1 : (Pre source target )) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i source 0)) /\ ((Znth i source 0) <= 122)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i target 0)) /\ ((Znth i target 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (source)))) (PreH7 : (((@Zlength Z) (target)) = n)),
  (IntArray.full ( &( "cnt" ) ) 26 ((@repeat_Z Z) (0) (26)) )
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  EX (counts: (@list Z)) ,
  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (CountedPrefix source target 0 counts ) ”
  &&  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z)  (PreH1 : (Pre source target )) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i source 0)) /\ ((Znth i source 0) <= 122)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i target 0)) /\ ((Znth i target 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (source)))) (PreH7 : (((@Zlength Z) (target)) = n)),
  TT && emp 
|--
  “ (CountedPrefix source target 0 ((@repeat_Z Z) (0) (26)) ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z)  (PreH1 : (Pre source target )) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i source 0)) /\ ((Znth i source 0) <= 122)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i target 0)) /\ ((Znth i target 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (source)))) (PreH7 : (((@Zlength Z) (target)) = n)),
  (CountedPrefix source target 0 ((@repeat_Z Z) (0) (26)) )
.

Definition solver_entail_wit_2 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i target 0) - 97 )) (((Znth ((Znth i target 0) - 97 ) ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) 0) + 1 )) (((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)))) )
  **  (CharArray.full t n target )
  **  (CharArray.full s n source )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  EX (counts_2: (@list Z)) ,
  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (CountedPrefix source target (i + 1 ) counts_2 ) ”
  &&  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  TT && emp 
|--
  “ (CountedPrefix source target (i + 1 ) ((@replace_Znth Z) (((Znth i target 0) - 97 )) (((Znth ((Znth i target 0) - 97 ) ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) 0) + 1 )) (((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)))) ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (CountedPrefix source target (i + 1 ) ((@replace_Znth Z) (((Znth i target 0) - 97 )) (((Znth ((Znth i target 0) - 97 ) ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) 0) + 1 )) (((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)))) )
.

Definition solver_entail_wit_3 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 26) ”
  &&  “ (CountedPrefix source target n counts_2 ) ”
  &&  “ (CountsEvenBefore counts_2 0 ) ”
  &&  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  TT && emp 
|--
  “ (CountsEvenBefore counts 0 ) ”
  &&  “ (CountedPrefix source target n counts ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (CountsEvenBefore counts 0 )
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (CountedPrefix source target n counts )
.

Definition solver_entail_wit_4 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (c < 26)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts )) (PreH12 : (CountsEvenBefore counts c )) (PreH13 : (((Znth c counts 0) % ( 2 ) ) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  EX (counts_2: (@list Z)) ,
  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 26) ”
  &&  “ (CountedPrefix source target n counts_2 ) ”
  &&  “ (CombinedOddAt source target c ) ”
  &&  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (c < 26)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts )) (PreH12 : (CountsEvenBefore counts c )) (PreH13 : (((Znth c counts 0) % ( 2 ) ) <> 0)),
  TT && emp 
|--
  “ (CombinedOddAt source target c ) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (c < 26)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts )) (PreH12 : (CountsEvenBefore counts c )) (PreH13 : (((Znth c counts 0) % ( 2 ) ) <> 0)),
  (CombinedOddAt source target c )
.

Definition solver_entail_wit_5 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (c >= 26)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts )) (PreH12 : (CountsEvenBefore counts c )),
  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (CountedPrefix source target n counts_2 ) ”
  &&  “ (CombinedEven source target ) ”
  &&  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (c >= 26)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts )) (PreH12 : (CountsEvenBefore counts c )),
  TT && emp 
|--
  “ (CombinedEven source target ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (c >= 26)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts )) (PreH12 : (CountsEvenBefore counts c )),
  (CombinedEven source target )
.

Definition solver_entail_wit_6 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (c < 26)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts )) (PreH12 : (CountsEvenBefore counts c )) (PreH13 : (((Znth c counts 0) % ( 2 ) ) = 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  EX (counts_2: (@list Z)) ,
  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= 26) ”
  &&  “ (CountedPrefix source target n counts_2 ) ”
  &&  “ (CountsEvenBefore counts_2 (c + 1 ) ) ”
  &&  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (c < 26)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts )) (PreH12 : (CountsEvenBefore counts c )) (PreH13 : (((Znth c counts 0) % ( 2 ) ) = 0)),
  TT && emp 
|--
  “ (CountsEvenBefore counts (c + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (c < 26)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts )) (PreH12 : (CountsEvenBefore counts c )) (PreH13 : (((Znth c counts 0) % ( 2 ) ) = 0)),
  (CountsEvenBefore counts (c + 1 ) )
.

Definition solver_entail_wit_7 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z))  (PreH1 : (Pre source target )) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (source)))) (PreH7 : (((@Zlength Z) (target)) = n)) (PreH8 : (CountedPrefix source target n counts )) (PreH9 : (CombinedEven source target )),
  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (ss: (@list Z))  (tt: (@list Z))  (ops: (@list (Z * Z)))  (is: (@list Z))  (js: (@list Z))  (counts_2: (@list Z)) ,
  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (2 * 0 )) ”
  &&  “ (0 = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt 0 ops ) ”
  &&  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi 0 is )
  **  (IntArray.undef_seg oi 0 (2 * n ) )
  **  (IntArray.full oj 0 js )
  **  (IntArray.undef_seg oj 0 (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (counts: (@list Z))  (PreH1 : (Pre source target )) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (source)))) (PreH7 : (((@Zlength Z) (target)) = n)) (PreH8 : (CountedPrefix source target n counts )) (PreH9 : (CombinedEven source target )),
  TT && emp 
|--
  EX (ops: (@list (Z * Z))) ,
  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (source))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (2 * 0 )) ”
  &&  “ (0 = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops (@nil Z) (@nil Z) ) ”
  &&  “ (RepairState source target source target 0 ops ) ”
  &&  emp
).

Definition solver_entail_wit_8 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (m: Z)  (PreH1 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH2 : (i < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= m)) (PreH13 : (m <= (2 * i ))) (PreH14 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH15 : (OperationLists ops is js )) (PreH16 : (RepairState source target ss tt i ops )),
  (CharArray.full t n tt )
  **  (CharArray.full s n ss )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (ss_2: (@list Z))  (tt_2: (@list Z))  (ops_2: (@list (Z * Z)))  (is_2: (@list Z))  (js_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss_2 0)) /\ ((Znth k ss_2 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt_2 0)) /\ ((Znth k tt_2 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((Znth i ss_2 0) <> (Znth i tt_2 0)) ”
  &&  “ (NoValueInRange ss_2 (Znth i ss_2 0) (i + 1 ) (i + 1 ) ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ (OperationLists ops_2 is_2 js_2 ) ”
  &&  “ (RepairState source target ss_2 tt_2 i ops_2 ) ”
  &&  (CharArray.full s n ss_2 )
  **  (CharArray.full t n tt_2 )
  **  (IntArray.full oi m is_2 )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js_2 )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (m: Z)  (PreH1 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH2 : (i < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= m)) (PreH13 : (m <= (2 * i ))) (PreH14 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH15 : (OperationLists ops is js )) (PreH16 : (RepairState source target ss tt i ops )),
  TT && emp 
|--
  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (m: Z)  (PreH1 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH2 : (i < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= m)) (PreH13 : (m <= (2 * i ))) (PreH14 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH15 : (OperationLists ops is js )) (PreH16 : (RepairState source target ss tt i ops )),
  (NoValueInRange ss (Znth i ss 0) (i + 1 ) (i + 1 ) )
.

Definition solver_entail_wit_9 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : ((Znth j ss 0) <> (Znth i ss 0))) (PreH2 : (j < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH16 : (0 <= m)) (PreH17 : (m <= (2 * i ))) (PreH18 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH19 : (OperationLists ops is js )) (PreH20 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (ss_2: (@list Z))  (tt_2: (@list Z))  (ops_2: (@list (Z * Z)))  (is_2: (@list Z))  (js_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss_2 0)) /\ ((Znth k ss_2 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt_2 0)) /\ ((Znth k tt_2 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ ((Znth i ss_2 0) <> (Znth i tt_2 0)) ”
  &&  “ (NoValueInRange ss_2 (Znth i ss_2 0) (i + 1 ) (j + 1 ) ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ (OperationLists ops_2 is_2 js_2 ) ”
  &&  “ (RepairState source target ss_2 tt_2 i ops_2 ) ”
  &&  (CharArray.full s n ss_2 )
  **  (CharArray.full t n tt_2 )
  **  (IntArray.full oi m is_2 )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js_2 )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : ((Znth j ss 0) <> (Znth i ss 0))) (PreH2 : (j < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH16 : (0 <= m)) (PreH17 : (m <= (2 * i ))) (PreH18 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH19 : (OperationLists ops is js )) (PreH20 : (RepairState source target ss tt i ops )),
  TT && emp 
|--
  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) (j + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_9_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : ((Znth j ss 0) <> (Znth i ss 0))) (PreH2 : (j < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH16 : (0 <= m)) (PreH17 : (m <= (2 * i ))) (PreH18 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH19 : (OperationLists ops is js )) (PreH20 : (RepairState source target ss tt i ops )),
  (NoValueInRange ss (Znth i ss 0) (i + 1 ) (j + 1 ) )
.

Definition solver_entail_wit_10 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH16 : (0 <= m)) (PreH17 : (m <= (2 * i ))) (PreH18 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH19 : (OperationLists ops is js )) (PreH20 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (ss_2: (@list Z))  (tt_2: (@list Z))  (ops_2: (@list (Z * Z)))  (is_2: (@list Z))  (js_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss_2 0)) /\ ((Znth k ss_2 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt_2 0)) /\ ((Znth k tt_2 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((Znth i ss_2 0) <> (Znth i tt_2 0)) ”
  &&  “ (NoValueInRange ss_2 (Znth i ss_2 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt_2 (Znth i ss_2 0) (i + 1 ) (i + 1 ) ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ (OperationLists ops_2 is_2 js_2 ) ”
  &&  “ (RepairState source target ss_2 tt_2 i ops_2 ) ”
  &&  (CharArray.full s n ss_2 )
  **  (CharArray.full t n tt_2 )
  **  (IntArray.full oi m is_2 )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js_2 )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH16 : (0 <= m)) (PreH17 : (m <= (2 * i ))) (PreH18 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH19 : (OperationLists ops is js )) (PreH20 : (RepairState source target ss tt i ops )),
  TT && emp 
|--
  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) (i + 1 ) ) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) n ) ”
  &&  emp
).

Definition solver_entail_wit_10_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH16 : (0 <= m)) (PreH17 : (m <= (2 * i ))) (PreH18 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH19 : (OperationLists ops is js )) (PreH20 : (RepairState source target ss tt i ops )),
  (NoValueInRange tt (Znth i ss 0) (i + 1 ) (i + 1 ) )
.

Definition solver_entail_wit_10_split_goal_2 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH16 : (0 <= m)) (PreH17 : (m <= (2 * i ))) (PreH18 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH19 : (OperationLists ops is js )) (PreH20 : (RepairState source target ss tt i ops )),
  (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )
.

Definition solver_entail_wit_11 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : ((Znth j tt 0) <> (Znth i ss 0))) (PreH2 : (j < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH16 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (ss_2: (@list Z))  (tt_2: (@list Z))  (ops_2: (@list (Z * Z)))  (is_2: (@list Z))  (js_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss_2 0)) /\ ((Znth k ss_2 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt_2 0)) /\ ((Znth k tt_2 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ ((Znth i ss_2 0) <> (Znth i tt_2 0)) ”
  &&  “ (NoValueInRange ss_2 (Znth i ss_2 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt_2 (Znth i ss_2 0) (i + 1 ) (j + 1 ) ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ (OperationLists ops_2 is_2 js_2 ) ”
  &&  “ (RepairState source target ss_2 tt_2 i ops_2 ) ”
  &&  (CharArray.full s n ss_2 )
  **  (CharArray.full t n tt_2 )
  **  (IntArray.full oi m is_2 )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js_2 )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : ((Znth j tt 0) <> (Znth i ss 0))) (PreH2 : (j < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH16 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  TT && emp 
|--
  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) (j + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_11_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : ((Znth j tt 0) <> (Znth i ss 0))) (PreH2 : (j < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH16 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (NoValueInRange tt (Znth i ss 0) (i + 1 ) (j + 1 ) )
.

Definition solver_entail_wit_12_1 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (IntArray.full oj ((m + 1 ) + 1 ) ((@app Z) (((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((i + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj ((m + 1 ) + 1 ) (2 * n ) )
  **  (IntArray.full oi ((m + 1 ) + 1 ) ((@app Z) (((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi ((m + 1 ) + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (ss_2: (@list Z))  (tt_2: (@list Z))  (ops_2: (@list (Z * Z)))  (is_2: (@list Z))  (js_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss_2 0)) /\ ((Znth k ss_2 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt_2 0)) /\ ((Znth k tt_2 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= ((m + 1 ) + 1 )) ”
  &&  “ (((m + 1 ) + 1 ) <= (2 * (i + 1 ) )) ”
  &&  “ (((m + 1 ) + 1 ) = ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ (OperationLists ops_2 is_2 js_2 ) ”
  &&  “ (RepairState source target ss_2 tt_2 (i + 1 ) ops_2 ) ”
  &&  (CharArray.full s n ss_2 )
  **  (CharArray.full t n tt_2 )
  **  (IntArray.full oi ((m + 1 ) + 1 ) is_2 )
  **  (IntArray.undef_seg oi ((m + 1 ) + 1 ) (2 * n ) )
  **  (IntArray.full oj ((m + 1 ) + 1 ) js_2 )
  **  (IntArray.undef_seg oj ((m + 1 ) + 1 ) (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  TT && emp 
|--
  EX (ops_2: (@list (Z * Z))) ,
  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) 0)) /\ ((Znth k ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) 0)) /\ ((Znth k ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) 0) <= 122))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (source))) ”
  &&  “ (0 <= ((((@Zlength (Z * Z)) (ops)) + 1 ) + 1 )) ”
  &&  “ (((((@Zlength (Z * Z)) (ops)) + 1 ) + 1 ) <= (2 * (i + 1 ) )) ”
  &&  “ (((((@Zlength (Z * Z)) (ops)) + 1 ) + 1 ) = ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ (OperationLists ops_2 ((@app Z) (((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((j + 1 )) ((@nil Z))))) ((@app Z) (((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((i + 1 )) ((@nil Z))))) ) ”
  &&  “ (RepairState source target ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) (i + 1 ) ops_2 ) ”
  &&  emp
).

Definition solver_entail_wit_12_2 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (m: Z)  (PreH1 : ((Znth i ss 0) = (Znth i tt 0))) (PreH2 : (i < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= m)) (PreH13 : (m <= (2 * i ))) (PreH14 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH15 : (OperationLists ops is js )) (PreH16 : (RepairState source target ss tt i ops )),
  (CharArray.full t n tt )
  **  (CharArray.full s n ss )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (ss_2: (@list Z))  (tt_2: (@list Z))  (ops_2: (@list (Z * Z)))  (is_2: (@list Z))  (js_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss_2 0)) /\ ((Znth k ss_2 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt_2 0)) /\ ((Znth k tt_2 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * (i + 1 ) )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ (OperationLists ops_2 is_2 js_2 ) ”
  &&  “ (RepairState source target ss_2 tt_2 (i + 1 ) ops_2 ) ”
  &&  (CharArray.full s n ss_2 )
  **  (CharArray.full t n tt_2 )
  **  (IntArray.full oi m is_2 )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js_2 )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (m: Z)  (PreH1 : ((Znth i ss 0) = (Znth i tt 0))) (PreH2 : (i < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= m)) (PreH13 : (m <= (2 * i ))) (PreH14 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH15 : (OperationLists ops is js )) (PreH16 : (RepairState source target ss tt i ops )),
  TT && emp 
|--
  “ (RepairState source target ss tt (i + 1 ) ops ) ”
  &&  emp
).

Definition solver_entail_wit_12_2_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (m: Z)  (PreH1 : ((Znth i ss 0) = (Znth i tt 0))) (PreH2 : (i < n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= m)) (PreH13 : (m <= (2 * i ))) (PreH14 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH15 : (OperationLists ops is js )) (PreH16 : (RepairState source target ss tt i ops )),
  (RepairState source target ss tt (i + 1 ) ops )
.

Definition solver_entail_wit_12_3 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((i + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (ss_2: (@list Z))  (tt_2: (@list Z))  (ops_2: (@list (Z * Z)))  (is_2: (@list Z))  (js_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss_2 0)) /\ ((Znth k ss_2 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt_2 0)) /\ ((Znth k tt_2 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (m + 1 )) ”
  &&  “ ((m + 1 ) <= (2 * (i + 1 ) )) ”
  &&  “ ((m + 1 ) = ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ (OperationLists ops_2 is_2 js_2 ) ”
  &&  “ (RepairState source target ss_2 tt_2 (i + 1 ) ops_2 ) ”
  &&  (CharArray.full s n ss_2 )
  **  (CharArray.full t n tt_2 )
  **  (IntArray.full oi (m + 1 ) is_2 )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (IntArray.full oj (m + 1 ) js_2 )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  TT && emp 
|--
  EX (ops_2: (@list (Z * Z))) ,
  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) 0)) /\ ((Znth k ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) 0)) /\ ((Znth k ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) 0) <= 122))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (source))) ”
  &&  “ (0 <= (((@Zlength (Z * Z)) (ops)) + 1 )) ”
  &&  “ ((((@Zlength (Z * Z)) (ops)) + 1 ) <= (2 * (i + 1 ) )) ”
  &&  “ ((((@Zlength (Z * Z)) (ops)) + 1 ) = ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ (OperationLists ops_2 ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) ((@app Z) (js) (((@cons Z) ((i + 1 )) ((@nil Z))))) ) ”
  &&  “ (RepairState source target ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) (i + 1 ) ops_2 ) ”
  &&  emp
).

Definition solver_return_wit_1 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (m: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= m)) (PreH12 : (m <= (2 * i ))) (PreH13 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH14 : (OperationLists ops is js )) (PreH15 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
|--
  EX (out: (@option (@list (Z * Z))))  (ops_2: (@list (Z * Z)))  (is_2: (@list Z))  (js_2: (@list Z)) ,
  “ (Spec source target out ) ”
  &&  “ (out = ((@Some (@list (Z * Z))) (ops_2))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ (((@Zlength (Z * Z)) (ops_2)) <= (2 * n )) ”
  &&  “ (((@Zlength Z) (is_2)) = ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ (((@Zlength Z) (js_2)) = ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength (Z * Z)) (ops_2)))) -> (((Znth q is_2 0) = (((@fst Z Z) ((Znth q ops_2 inhabitant))) + 1 )) /\ ((Znth q js_2 0) = (((@snd Z Z) ((Znth q ops_2 inhabitant))) + 1 )))) ”
  &&  (CharArray.full_shape s n )
  **  (CharArray.full_shape t n )
  **  (IntArray.full oi ((@Zlength (Z * Z)) (ops_2)) is_2 )
  **  (IntArray.undef_seg oi ((@Zlength (Z * Z)) (ops_2)) (2 * n ) )
  **  (IntArray.full oj ((@Zlength (Z * Z)) (ops_2)) js_2 )
  **  (IntArray.undef_seg oj ((@Zlength (Z * Z)) (ops_2)) (2 * n ) )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (m: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= m)) (PreH12 : (m <= (2 * i ))) (PreH13 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH14 : (OperationLists ops is js )) (PreH15 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
|--
  EX (ops_2: (@list (Z * Z)))  (is_2: (@list Z))  (js_2: (@list Z)) ,
  “ (Spec source target ((@Some (@list (Z * Z))) (ops_2)) ) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ (((@Zlength (Z * Z)) (ops_2)) <= (2 * n )) ”
  &&  “ (((@Zlength Z) (is_2)) = ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ (((@Zlength Z) (js_2)) = ((@Zlength (Z * Z)) (ops_2))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength (Z * Z)) (ops_2)))) -> (((Znth q is_2 0) = (((@fst Z Z) ((Znth q ops_2 inhabitant))) + 1 )) /\ ((Znth q js_2 0) = (((@snd Z Z) ((Znth q ops_2 inhabitant))) + 1 )))) ”
  &&  (CharArray.full_shape s n )
  **  (CharArray.full_shape t n )
  **  (IntArray.full oi ((@Zlength (Z * Z)) (ops_2)) is_2 )
  **  (IntArray.undef_seg oi ((@Zlength (Z * Z)) (ops_2)) (2 * n ) )
  **  (IntArray.full oj ((@Zlength (Z * Z)) (ops_2)) js_2 )
  **  (IntArray.undef_seg oj ((@Zlength (Z * Z)) (ops_2)) (2 * n ) )
).

Definition solver_return_wit_2 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH16 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
|--
  EX (out: (@option (@list (Z * Z))))  (oi_cells: (@list (@option Z)))  (oj_cells: (@list (@option Z))) ,
  “ (Spec source target out ) ”
  &&  “ (out = (@None (@list (Z * Z)))) ”
  &&  “ ((-1) = (-1)) ”
  &&  (CharArray.full_shape s n )
  **  (CharArray.full_shape t n )
  **  (IntArray.mixed_full oi (2 * n ) oi_cells )
  **  (IntArray.mixed_full oj (2 * n ) oj_cells )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j >= n)) (PreH2 : (j >= n)) (PreH3 : (Pre source target )) (PreH4 : (2 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH8 : (n = ((@Zlength Z) (source)))) (PreH9 : (((@Zlength Z) (target)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH15 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH16 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
|--
  EX (oi_cells: (@list (@option Z)))  (oj_cells: (@list (@option Z))) ,
  “ (Spec source target (@None (@list (Z * Z))) ) ”
  &&  (CharArray.full_shape s n )
  **  (CharArray.full_shape t n )
  **  (IntArray.mixed_full oi (2 * n ) oi_cells )
  **  (IntArray.mixed_full oj (2 * n ) oj_cells )
).

Definition solver_return_wit_3 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (Pre source target )) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (n = ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (target)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c < 26)) (PreH8 : (CountedPrefix source target n counts )) (PreH9 : (CombinedOddAt source target c )),
  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  EX (out: (@option (@list (Z * Z))))  (oi_cells: (@list (@option Z)))  (oj_cells: (@list (@option Z))) ,
  “ (Spec source target out ) ”
  &&  “ (out = (@None (@list (Z * Z)))) ”
  &&  “ ((-1) = (-1)) ”
  &&  (CharArray.full_shape s n )
  **  (CharArray.full_shape t n )
  **  (IntArray.mixed_full oi (2 * n ) oi_cells )
  **  (IntArray.mixed_full oj (2 * n ) oj_cells )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (Pre source target )) (PreH2 : (2 <= n)) (PreH3 : (n <= 50)) (PreH4 : (n = ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (target)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c < 26)) (PreH8 : (CountedPrefix source target n counts )) (PreH9 : (CombinedOddAt source target c )),
  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  EX (oi_cells: (@list (@option Z)))  (oj_cells: (@list (@option Z))) ,
  “ (Spec source target (@None (@list (Z * Z))) ) ”
  &&  (CharArray.full_shape s n )
  **  (CharArray.full_shape t n )
  **  (IntArray.mixed_full oi (2 * n ) oi_cells )
  **  (IntArray.mixed_full oj (2 * n ) oj_cells )
).

Definition solver_partial_solve_wit_1 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (i < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (CountedPrefix source target i counts ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i source 0))
  **  (CharArray.missing_i s i 0 n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_2 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (i < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (CountedPrefix source target i counts ) ”
  &&  (((( &( "cnt" ) ) + (((Znth i source 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth i source 0) - 97 ) counts 0))
  **  (IntArray.missing_i ( &( "cnt" ) ) ((Znth i source 0) - 97 ) 0 26 counts )
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
.

Definition solver_partial_solve_wit_3 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (i < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (CountedPrefix source target i counts ) ”
  &&  (((( &( "cnt" ) ) + (((Znth i source 0) - 97 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "cnt" ) ) ((Znth i source 0) - 97 ) 0 26 counts )
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
.

Definition solver_partial_solve_wit_4 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (i < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (CountedPrefix source target i counts ) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char  |-> (Znth i target 0))
  **  (CharArray.missing_i t i 0 n target )
  **  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full s n source )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
.

Definition solver_partial_solve_wit_5 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (CharArray.full t n target )
  **  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full s n source )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (i < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (CountedPrefix source target i counts ) ”
  &&  (((( &( "cnt" ) ) + (((Znth i target 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth i target 0) - 97 ) ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) 0))
  **  (IntArray.missing_i ( &( "cnt" ) ) ((Znth i target 0) - 97 ) 0 26 ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full t n target )
  **  (CharArray.full s n source )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
.

Definition solver_partial_solve_wit_6 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CountedPrefix source target i counts )),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full t n target )
  **  (CharArray.full s n source )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
|--
  “ (i < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (CountedPrefix source target i counts ) ”
  &&  (((( &( "cnt" ) ) + (((Znth i target 0) - 97 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "cnt" ) ) ((Znth i target 0) - 97 ) 0 26 ((@replace_Znth Z) (((Znth i source 0) - 97 )) (((Znth ((Znth i source 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full t n target )
  **  (CharArray.full s n source )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
.

Definition solver_partial_solve_wit_7 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (counts: (@list Z)) (c: Z)  (PreH1 : (c < 26)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c <= 26)) (PreH11 : (CountedPrefix source target n counts )) (PreH12 : (CountsEvenBefore counts c )),
  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (c < 26) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 26) ”
  &&  “ (CountedPrefix source target n counts ) ”
  &&  “ (CountsEvenBefore counts c ) ”
  &&  (((( &( "cnt" ) ) + (c * sizeof(INT)))) # Int  |-> (Znth c counts 0))
  **  (IntArray.missing_i ( &( "cnt" ) ) c 0 26 counts )
  **  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )
.

Definition solver_partial_solve_wit_8 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (m: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= m)) (PreH12 : (m <= (2 * i ))) (PreH13 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH14 : (OperationLists ops is js )) (PreH15 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (i < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ss 0))
  **  (CharArray.missing_i s i 0 n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_9 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (m: Z)  (PreH1 : (i < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= m)) (PreH12 : (m <= (2 * i ))) (PreH13 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH14 : (OperationLists ops is js )) (PreH15 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (i < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char  |-> (Znth i tt 0))
  **  (CharArray.missing_i t i 0 n tt )
  **  (CharArray.full s n ss )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_10 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH14 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH15 : (0 <= m)) (PreH16 : (m <= (2 * i ))) (PreH17 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH18 : (OperationLists ops is js )) (PreH19 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char  |-> (Znth j ss 0))
  **  (CharArray.missing_i s j 0 n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_11 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH14 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH15 : (0 <= m)) (PreH16 : (m <= (2 * i ))) (PreH17 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH18 : (OperationLists ops is js )) (PreH19 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ss 0))
  **  (CharArray.missing_i s i 0 n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_12 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j ss 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char  |-> (Znth j ss 0))
  **  (CharArray.missing_i s j 0 n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_13 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j ss 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char  |-> (Znth i tt 0))
  **  (CharArray.missing_i t i 0 n tt )
  **  (CharArray.full s n ss )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_14 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (CharArray.full t n tt )
  **  (CharArray.full s n ss )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j ss 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s j 0 n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_15 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j ss 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i t i 0 n tt )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_16 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j ss 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((oi + (m * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) )
  **  (IntArray.full oi m is )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_17 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j ss 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) j )) (PreH17 : (0 <= m)) (PreH18 : (m <= (2 * i ))) (PreH19 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH20 : (OperationLists ops is js )) (PreH21 : (RepairState source target ss tt i ops )),
  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j ss 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((oj + (m * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i tt 0)) (ss)) )
  **  (IntArray.full oj m js )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_18 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH14 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH15 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH16 : (0 <= m)) (PreH17 : (m <= (2 * i ))) (PreH18 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH19 : (OperationLists ops is js )) (PreH20 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char  |-> (Znth j tt 0))
  **  (CharArray.missing_i t j 0 n tt )
  **  (CharArray.full s n ss )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_19 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : (Pre source target )) (PreH3 : (2 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH7 : (n = ((@Zlength Z) (source)))) (PreH8 : (((@Zlength Z) (target)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH14 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH15 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH16 : (0 <= m)) (PreH17 : (m <= (2 * i ))) (PreH18 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH19 : (OperationLists ops is js )) (PreH20 : (RepairState source target ss tt i ops )),
  (CharArray.full t n tt )
  **  (CharArray.full s n ss )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ss 0))
  **  (CharArray.missing_i s i 0 n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_20 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j tt 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char  |-> (Znth j ss 0))
  **  (CharArray.missing_i s j 0 n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_21 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j tt 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char  |-> (Znth j tt 0))
  **  (CharArray.missing_i t j 0 n tt )
  **  (CharArray.full s n ss )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_22 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (CharArray.full t n tt )
  **  (CharArray.full s n ss )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j tt 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s j 0 n ss )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_23 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  (CharArray.full t n tt )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j tt 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i t j 0 n tt )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_24 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  (IntArray.full oi m is )
  **  (IntArray.undef_seg oi m (2 * n ) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j tt 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((oi + (m * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  (IntArray.full oi m is )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_25 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  (IntArray.full oj m js )
  **  (IntArray.undef_seg oj m (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j tt 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((oj + (m * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  (IntArray.full oj m js )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_26 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j tt 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char  |-> (Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0))
  **  (CharArray.missing_i s j 0 n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_27 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j tt 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0))
  **  (CharArray.missing_i t i 0 n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_28 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j tt 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((s + (j * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s j 0 n ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) )
  **  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_29 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) )
  **  (CharArray.full t n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j tt 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i t i 0 n ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) )
  **  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_30 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) )
  **  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi (m + 1 ) (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j tt 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((oi + ((m + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg oi ((m + 1 ) + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) )
  **  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full oi (m + 1 ) ((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_31 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (oi: Z) (oj: Z) (ss: (@list Z)) (tt: (@list Z)) (ops: (@list (Z * Z))) (is: (@list Z)) (js: (@list Z)) (counts: (@list Z)) (i: Z) (j: Z) (m: Z)  (PreH1 : (j < n)) (PreH2 : ((Znth j tt 0) = (Znth i ss 0))) (PreH3 : (j < n)) (PreH4 : (Pre source target )) (PreH5 : (2 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122)))) (PreH9 : (n = ((@Zlength Z) (source)))) (PreH10 : (((@Zlength Z) (target)) = n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : ((Znth i ss 0) <> (Znth i tt 0))) (PreH16 : (NoValueInRange ss (Znth i ss 0) (i + 1 ) n )) (PreH17 : (NoValueInRange tt (Znth i ss 0) (i + 1 ) j )) (PreH18 : (0 <= m)) (PreH19 : (m <= (2 * i ))) (PreH20 : (m = ((@Zlength (Z * Z)) (ops)))) (PreH21 : (OperationLists ops is js )) (PreH22 : (RepairState source target ss tt i ops )),
  (IntArray.full oi ((m + 1 ) + 1 ) ((@app Z) (((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi ((m + 1 ) + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) )
  **  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oj (m + 1 ) (2 * n ) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (j < n) ”
  &&  “ ((Znth j tt 0) = (Znth i ss 0)) ”
  &&  “ (j < n) ”
  &&  “ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k ss 0)) /\ ((Znth k ss 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((97 <= (Znth k tt 0)) /\ ((Znth k tt 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ ((Znth i ss 0) <> (Znth i tt 0)) ”
  &&  “ (NoValueInRange ss (Znth i ss 0) (i + 1 ) n ) ”
  &&  “ (NoValueInRange tt (Znth i ss 0) (i + 1 ) j ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= (2 * i )) ”
  &&  “ (m = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (OperationLists ops is js ) ”
  &&  “ (RepairState source target ss tt i ops ) ”
  &&  (((oj + ((m + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg oj ((m + 1 ) + 1 ) (2 * n ) )
  **  (IntArray.full oi ((m + 1 ) + 1 ) ((@app Z) (((@app Z) (is) (((@cons Z) ((j + 1 )) ((@nil Z)))))) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.undef_seg oi ((m + 1 ) + 1 ) (2 * n ) )
  **  (CharArray.full t n ((@replace_Znth Z) (i) ((Znth j ((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)) 0)) (((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)))) )
  **  (CharArray.full s n ((@replace_Znth Z) (j) ((Znth i ((@replace_Znth Z) (j) ((Znth j ss 0)) (tt)) 0)) (((@replace_Znth Z) (j) ((Znth j tt 0)) (ss)))) )
  **  (IntArray.full oj (m + 1 ) ((@app Z) (js) (((@cons Z) ((j + 1 )) ((@nil Z))))) )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Module Type VC_Correct.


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
Axiom proof_of_solver_safety_wit_50 : solver_safety_wit_50.
Axiom proof_of_solver_safety_wit_51 : solver_safety_wit_51.
Axiom proof_of_solver_safety_wit_52 : solver_safety_wit_52.
Axiom proof_of_solver_safety_wit_53 : solver_safety_wit_53.
Axiom proof_of_solver_safety_wit_54 : solver_safety_wit_54.
Axiom proof_of_solver_safety_wit_55 : solver_safety_wit_55.
Axiom proof_of_solver_safety_wit_56 : solver_safety_wit_56.
Axiom proof_of_solver_safety_wit_57 : solver_safety_wit_57.
Axiom proof_of_solver_safety_wit_58 : solver_safety_wit_58.
Axiom proof_of_solver_safety_wit_59 : solver_safety_wit_59.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1.
Axiom proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2.
Axiom proof_of_solver_entail_wit_12_3 : solver_entail_wit_12_3.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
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
Axiom proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18.
Axiom proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19.
Axiom proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20.
Axiom proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21.
Axiom proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22.
Axiom proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23.
Axiom proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24.
Axiom proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25.
Axiom proof_of_solver_partial_solve_wit_26 : solver_partial_solve_wit_26.
Axiom proof_of_solver_partial_solve_wit_27 : solver_partial_solve_wit_27.
Axiom proof_of_solver_partial_solve_wit_28 : solver_partial_solve_wit_28.
Axiom proof_of_solver_partial_solve_wit_29 : solver_partial_solve_wit_29.
Axiom proof_of_solver_partial_solve_wit_30 : solver_partial_solve_wit_30.
Axiom proof_of_solver_partial_solve_wit_31 : solver_partial_solve_wit_31.

End VC_Correct.
