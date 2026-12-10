From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_lib.
Local Open Scope sac.

Module Specs.
Module query.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (a: (@list Z)),
ALL (bit_l: (@list Z)),
ALL (n: Z),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as bit), (_ as pos)) =>
  (“ (1 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (FenwickRep a bit_l n ) ”
  &&  “ forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX))) ”
  &&  (IntArray.full bit (n + 1 ) bit_l )))
  (fun '((_ as bit), (_ as pos)) retval =>
  (“ (retval = (FenwickPrefixSum (a) (pos))) ”
  &&  (IntArray.full bit (n + 1 ) bit_l )))
  F.
End query.
Module add.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (a: (@list Z)),
ALL (bit_l: (@list Z)),
HoareFun ([ * i32; i32; i32; i32], void)%ctype
  (fun '((_ as bit), ((_ as n), ((_ as pos), (_ as delta)))) =>
  (“ (1 <= n) ”
  &&  “ ((2 * n ) <= INT_MAX) ”
  &&  “ (1 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (FenwickRep a bit_l n ) ”
  &&  “ forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX))) ”
  &&  “ forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX))) ”
  &&  (IntArray.full bit (n + 1 ) bit_l )))
  (fun '((_ as bit), ((_ as n), ((_ as pos), (_ as delta)))) (_ : unit) =>
  (EX (bit_l1: (@list Z)) ,
  “ (FenwickRep (FenwickAddArray (a) (pos) (delta)) bit_l1 n ) ”
  &&  (IntArray.full bit (n + 1 ) bit_l1 )))
  F.
End add.
Module lowbit.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (1 <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (FenwickLowbit (x))) ”
  &&  emp))
  F.
End lowbit.
End Specs.

Module FnPtrSpec.
Module query.
Definition default : Assertion :=
  func_ptr_spec ( &( "query" ) ) Specs.query.default.
End query.
Module add.
Definition default : Assertion :=
  func_ptr_spec ( &( "add" ) ) Specs.add.default.
End add.
Module lowbit.
Definition default : Assertion :=
  func_ptr_spec ( &( "lowbit" ) ) Specs.lowbit.default.
End lowbit.
End FnPtrSpec.

(*----- Function lowbit -----*)

Definition lowbit_safety_wit_1 :=
forall (x: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= INT_MAX)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (x <> (INT_MIN)) ”
.

Definition lowbit_return_wit_1 :=
(
forall (x: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((Z.land x (-x)) = (FenwickLowbit (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((Z.land x (-x)) = (FenwickLowbit (x))) ”
  &&  emp
).

Definition lowbit_return_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= INT_MAX)),
  ((Z.land x (-x)) = (FenwickLowbit (x)))
.

(*----- Function add -----*)

Definition add_safety_wit_1 :=
(
forall (a: (@list Z)) (bit_l: (@list Z)) (bit: Z) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z)  (PreH1 : (pos_2 <= n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n ) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n ))) (PreH8 : (FenwickRep a bit_l n )) (PreH9 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (IntArray.full bit (n + 1 ) bit_cur )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "delta" ) )) # Int  |-> delta)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
|--
  “ (((Znth pos_2 bit_cur 0) + delta ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth pos_2 bit_cur 0) + delta )) ”
) \/
(
forall (a: (@list Z)) (bit_l: (@list Z)) (bit: Z) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z)  (PreH1 : (pos_2 <= n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n ) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n ))) (PreH8 : (FenwickRep a bit_l n )) (PreH9 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (IntArray.full bit (n + 1 ) bit_cur )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "delta" ) )) # Int  |-> delta)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
|--
  “ (((Znth pos_2 bit_cur 0) + delta ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth pos_2 bit_cur 0) + delta )) ”
).

Definition add_safety_wit_1_split_goal_1 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (bit: Z) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z)  (PreH1 : (pos_2 <= n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n ) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n ))) (PreH8 : (FenwickRep a bit_l n )) (PreH9 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (IntArray.full bit (n + 1 ) bit_cur )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "delta" ) )) # Int  |-> delta)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
|--
  “ (((Znth pos_2 bit_cur 0) + delta ) <= INT_MAX) ”
.

Definition add_safety_wit_1_split_goal_2 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (bit: Z) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z)  (PreH1 : (pos_2 <= n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n ) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n ))) (PreH8 : (FenwickRep a bit_l n )) (PreH9 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (IntArray.full bit (n + 1 ) bit_cur )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "delta" ) )) # Int  |-> delta)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
|--
  “ ((INT_MIN) <= ((Znth pos_2 bit_cur 0) + delta )) ”
.

Definition add_safety_wit_2 :=
(
forall (a: (@list Z)) (bit_l: (@list Z)) (bit: Z) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n ) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n ))) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (IntArray.full bit (n + 1 ) ((@replace_Znth Z) (pos_2) (((Znth pos_2 bit_cur 0) + delta )) (bit_cur)) )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "delta" ) )) # Int  |-> delta)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
|--
  “ ((pos_2 + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos_2 + retval )) ”
) \/
(
forall (a: (@list Z)) (bit_l: (@list Z)) (bit: Z) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n ) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n ))) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (IntArray.full bit (n + 1 ) ((@replace_Znth Z) (pos_2) (((Znth pos_2 bit_cur 0) + delta )) (bit_cur)) )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "delta" ) )) # Int  |-> delta)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
|--
  “ ((pos_2 + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos_2 + retval )) ”
).

Definition add_safety_wit_2_split_goal_1 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (bit: Z) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n ) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n ))) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (IntArray.full bit (n + 1 ) ((@replace_Znth Z) (pos_2) (((Znth pos_2 bit_cur 0) + delta )) (bit_cur)) )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "delta" ) )) # Int  |-> delta)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
|--
  “ ((pos_2 + retval ) <= INT_MAX) ”
.

Definition add_safety_wit_2_split_goal_2 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (bit: Z) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n ) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n ))) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (IntArray.full bit (n + 1 ) ((@replace_Znth Z) (pos_2) (((Znth pos_2 bit_cur 0) + delta )) (bit_cur)) )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "delta" ) )) # Int  |-> delta)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
|--
  “ ((INT_MIN) <= (pos_2 + retval )) ”
.

Definition add_entail_wit_1 :=
(
forall (a: (@list Z)) (bit_l: (@list Z)) (bit: Z) (n: Z) (pos: Z) (delta: Z)  (PreH1 : (1 <= n)) (PreH2 : ((2 * n ) <= INT_MAX)) (PreH3 : (1 <= pos)) (PreH4 : (pos <= n)) (PreH5 : (FenwickRep a bit_l n )) (PreH6 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH7 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))),
  (IntArray.full bit (n + 1 ) bit_l )
|--
  EX (bit_cur: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ ((2 * n ) <= INT_MAX) ”
  &&  “ (1 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (1 <= pos) ”
  &&  “ (pos <= (2 * n )) ”
  &&  “ (FenwickRep a bit_l n ) ”
  &&  “ forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX))) ”
  &&  “ (FenwickAddProgress bit_l bit_cur n pos pos delta ) ”
  &&  (IntArray.full bit (n + 1 ) bit_cur )
) \/
(
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (delta: Z)  (PreH1 : (1 <= n)) (PreH2 : ((2 * n ) <= INT_MAX)) (PreH3 : (1 <= pos)) (PreH4 : (pos <= n)) (PreH5 : (FenwickRep a bit_l n )) (PreH6 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH7 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))),
  TT && emp 
|--
  “ (FenwickAddProgress bit_l bit_l n pos pos delta ) ”
  &&  emp
).

Definition add_entail_wit_1_split_goal_1 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (delta: Z)  (PreH1 : (1 <= n)) (PreH2 : ((2 * n ) <= INT_MAX)) (PreH3 : (1 <= pos)) (PreH4 : (pos <= n)) (PreH5 : (FenwickRep a bit_l n )) (PreH6 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH7 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))),
  (FenwickAddProgress bit_l bit_l n pos pos delta )
.

Definition add_entail_wit_2 :=
(
forall (a: (@list Z)) (bit_l: (@list Z)) (bit: Z) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n ) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n ))) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (IntArray.full bit (n + 1 ) ((@replace_Znth Z) (pos_2) (((Znth pos_2 bit_cur 0) + delta )) (bit_cur)) )
|--
  EX (bit_cur_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ ((2 * n ) <= INT_MAX) ”
  &&  “ (1 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (1 <= (pos_2 + retval )) ”
  &&  “ ((pos_2 + retval ) <= (2 * n )) ”
  &&  “ (FenwickRep a bit_l n ) ”
  &&  “ forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX))) ”
  &&  “ (FenwickAddProgress bit_l bit_cur_2 n pos (pos_2 + retval ) delta ) ”
  &&  (IntArray.full bit (n + 1 ) bit_cur_2 )
) \/
(
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n ) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n ))) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  TT && emp 
|--
  “ (FenwickAddProgress bit_l ((@replace_Znth Z) (pos_2) (((Znth pos_2 bit_cur 0) + delta )) (bit_cur)) n pos (pos_2 + retval ) delta ) ”
  &&  “ ((pos_2 + retval ) <= (2 * n )) ”
  &&  “ (1 <= (pos_2 + retval )) ”
  &&  emp
).

Definition add_entail_wit_2_split_goal_1 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n ) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n ))) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (FenwickAddProgress bit_l ((@replace_Znth Z) (pos_2) (((Znth pos_2 bit_cur 0) + delta )) (bit_cur)) n pos (pos_2 + retval ) delta )
.

Definition add_entail_wit_2_split_goal_2 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n ) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n ))) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  ((pos_2 + retval ) <= (2 * n ))
.

Definition add_entail_wit_2_split_goal_3 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 <= n)) (PreH3 : (1 <= n)) (PreH4 : ((2 * n ) <= INT_MAX)) (PreH5 : (1 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (1 <= pos_2)) (PreH8 : (pos_2 <= (2 * n ))) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH11 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (1 <= (pos_2 + retval ))
.

Definition add_return_wit_1 :=
(
forall (a: (@list Z)) (bit_l: (@list Z)) (bit: Z) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z)  (PreH1 : (pos_2 > n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n ) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n ))) (PreH8 : (FenwickRep a bit_l n )) (PreH9 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (IntArray.full bit (n + 1 ) bit_cur )
|--
  EX (bit_l1: (@list Z)) ,
  “ (FenwickRep (FenwickAddArray (a) (pos) (delta)) bit_l1 n ) ”
  &&  (IntArray.full bit (n + 1 ) bit_l1 )
) \/
(
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z)  (PreH1 : (pos_2 > n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n ) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n ))) (PreH8 : (FenwickRep a bit_l n )) (PreH9 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  TT && emp 
|--
  “ (FenwickRep (FenwickAddArray (a) (pos) (delta)) bit_cur n ) ”
  &&  emp
).

Definition add_return_wit_1_split_goal_1 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z)  (PreH1 : (pos_2 > n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n ) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n ))) (PreH8 : (FenwickRep a bit_l n )) (PreH9 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (FenwickRep (FenwickAddArray (a) (pos) (delta)) bit_cur n )
.

Definition add_partial_solve_wit_1 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (bit: Z) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z)  (PreH1 : (pos_2 <= n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n ) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n ))) (PreH8 : (FenwickRep a bit_l n )) (PreH9 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (IntArray.full bit (n + 1 ) bit_cur )
|--
  “ (pos_2 <= n) ”
  &&  “ (1 <= n) ”
  &&  “ ((2 * n ) <= INT_MAX) ”
  &&  “ (1 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (1 <= pos_2) ”
  &&  “ (pos_2 <= (2 * n )) ”
  &&  “ (FenwickRep a bit_l n ) ”
  &&  “ forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX))) ”
  &&  “ (FenwickAddProgress bit_l bit_cur n pos pos_2 delta ) ”
  &&  (((bit + (pos_2 * sizeof(INT)))) # Int  |-> (Znth pos_2 bit_cur 0))
  **  (IntArray.missing_i bit pos_2 0 (n + 1 ) bit_cur )
.

Definition add_partial_solve_wit_2 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (bit: Z) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z)  (PreH1 : (pos_2 <= n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n ) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n ))) (PreH8 : (FenwickRep a bit_l n )) (PreH9 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (IntArray.full bit (n + 1 ) bit_cur )
|--
  “ (pos_2 <= n) ”
  &&  “ (1 <= n) ”
  &&  “ ((2 * n ) <= INT_MAX) ”
  &&  “ (1 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (1 <= pos_2) ”
  &&  “ (pos_2 <= (2 * n )) ”
  &&  “ (FenwickRep a bit_l n ) ”
  &&  “ forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX))) ”
  &&  “ (FenwickAddProgress bit_l bit_cur n pos pos_2 delta ) ”
  &&  (((bit + (pos_2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i bit pos_2 0 (n + 1 ) bit_cur )
.

Definition add_partial_solve_wit_3 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (bit: Z) (n: Z) (pos: Z) (delta: Z) (bit_cur: (@list Z)) (pos_2: Z)  (PreH1 : (pos_2 <= n)) (PreH2 : (1 <= n)) (PreH3 : ((2 * n ) <= INT_MAX)) (PreH4 : (1 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (1 <= pos_2)) (PreH7 : (pos_2 <= (2 * n ))) (PreH8 : (FenwickRep a bit_l n )) (PreH9 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX)))) (PreH10 : (FenwickAddProgress bit_l bit_cur n pos pos_2 delta )),
  (IntArray.full bit (n + 1 ) ((@replace_Znth Z) (pos_2) (((Znth pos_2 bit_cur 0) + delta )) (bit_cur)) )
|--
  “ (1 <= pos_2) ”
  &&  “ (pos_2 <= INT_MAX) ”
  &&  “ (pos_2 <= n) ”
  &&  “ (1 <= n) ”
  &&  “ ((2 * n ) <= INT_MAX) ”
  &&  “ (1 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (1 <= pos_2) ”
  &&  “ (pos_2 <= (2 * n )) ”
  &&  “ (FenwickRep a bit_l n ) ”
  &&  “ forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX))) ”
  &&  “ (FenwickAddProgress bit_l bit_cur n pos pos_2 delta ) ”
  &&  (IntArray.full bit (n + 1 ) ((@replace_Znth Z) (pos_2) (((Znth pos_2 bit_cur 0) + delta )) (bit_cur)) )
.

(*----- Function query -----*)

Definition query_safety_wit_1 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (bit: Z) (pos: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= pos)) (PreH4 : (pos <= n)) (PreH5 : (FenwickRep a bit_l n )) (PreH6 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  (IntArray.full bit (n + 1 ) bit_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition query_safety_wit_2 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (pos_2: Z) (sum_2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= pos_2)) (PreH4 : (pos_2 <= pos)) (PreH5 : (pos <= n)) (PreH6 : (INT_MIN <= sum_2)) (PreH7 : (sum_2 <= INT_MAX)) (PreH8 : (FenwickRep a bit_l n )) (PreH9 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH10 : (FenwickQueryState a pos pos_2 sum_2 )),
  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray.full bit (n + 1 ) bit_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition query_safety_wit_3 :=
(
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (pos_2: Z) (sum_2: Z)  (PreH1 : (pos_2 > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2 )),
  (IntArray.full bit (n + 1 ) bit_l )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
|--
  “ ((sum_2 + (Znth pos_2 bit_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum_2 + (Znth pos_2 bit_l 0) )) ”
) \/
(
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (pos_2: Z) (sum_2: Z)  (PreH1 : (pos_2 > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2 )),
  (IntArray.full bit (n + 1 ) bit_l )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
|--
  “ ((sum_2 + (Znth pos_2 bit_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum_2 + (Znth pos_2 bit_l 0) )) ”
).

Definition query_safety_wit_3_split_goal_1 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (pos_2: Z) (sum_2: Z)  (PreH1 : (pos_2 > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2 )),
  (IntArray.full bit (n + 1 ) bit_l )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
|--
  “ ((sum_2 + (Znth pos_2 bit_l 0) ) <= INT_MAX) ”
.

Definition query_safety_wit_3_split_goal_2 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (pos_2: Z) (sum_2: Z)  (PreH1 : (pos_2 > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2 )),
  (IntArray.full bit (n + 1 ) bit_l )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
|--
  “ ((INT_MIN) <= (sum_2 + (Znth pos_2 bit_l 0) )) ”
.

Definition query_safety_wit_4 :=
(
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (pos_2: Z) (sum_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n )) (PreH11 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2 )),
  (IntArray.full bit (n + 1 ) bit_l )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
  **  ((( &( "sum" ) )) # Int  |-> (sum_2 + (Znth pos_2 bit_l 0) ))
|--
  “ ((pos_2 - retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos_2 - retval )) ”
) \/
(
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (pos_2: Z) (sum_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n )) (PreH11 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2 )),
  (IntArray.full bit (n + 1 ) bit_l )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
  **  ((( &( "sum" ) )) # Int  |-> (sum_2 + (Znth pos_2 bit_l 0) ))
|--
  “ ((pos_2 - retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos_2 - retval )) ”
).

Definition query_safety_wit_4_split_goal_1 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (pos_2: Z) (sum_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n )) (PreH11 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2 )),
  (IntArray.full bit (n + 1 ) bit_l )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
  **  ((( &( "sum" ) )) # Int  |-> (sum_2 + (Znth pos_2 bit_l 0) ))
|--
  “ ((pos_2 - retval ) <= INT_MAX) ”
.

Definition query_safety_wit_4_split_goal_2 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (pos_2: Z) (sum_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n )) (PreH11 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2 )),
  (IntArray.full bit (n + 1 ) bit_l )
  **  ((( &( "bit" ) )) # Ptr  |-> bit)
  **  ((( &( "pos" ) )) # Int  |-> pos_2)
  **  ((( &( "sum" ) )) # Int  |-> (sum_2 + (Znth pos_2 bit_l 0) ))
|--
  “ ((INT_MIN) <= (pos_2 - retval )) ”
.

Definition query_entail_wit_1 :=
(
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (bit: Z) (pos: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= pos)) (PreH4 : (pos <= n)) (PreH5 : (FenwickRep a bit_l n )) (PreH6 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))),
  (IntArray.full bit (n + 1 ) bit_l )
|--
  “ (1 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (INT_MIN <= 0) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (FenwickRep a bit_l n ) ”
  &&  “ forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX))) ”
  &&  “ (FenwickQueryState a pos pos 0 ) ”
  &&  (IntArray.full bit (n + 1 ) bit_l )
) \/
(
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= pos)) (PreH4 : (pos <= n)) (PreH5 : (FenwickRep a bit_l n )) (PreH6 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))),
  TT && emp 
|--
  “ (FenwickQueryState a pos pos 0 ) ”
  &&  emp
).

Definition query_entail_wit_1_split_goal_1 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= pos)) (PreH4 : (pos <= n)) (PreH5 : (FenwickRep a bit_l n )) (PreH6 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))),
  (FenwickQueryState a pos pos 0 )
.

Definition query_entail_wit_2 :=
(
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (pos_2: Z) (sum_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n )) (PreH11 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2 )),
  (IntArray.full bit (n + 1 ) bit_l )
|--
  “ (1 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= (pos_2 - retval )) ”
  &&  “ ((pos_2 - retval ) <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (INT_MIN <= (sum_2 + (Znth pos_2 bit_l 0) )) ”
  &&  “ ((sum_2 + (Znth pos_2 bit_l 0) ) <= INT_MAX) ”
  &&  “ (FenwickRep a bit_l n ) ”
  &&  “ forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX))) ”
  &&  “ (FenwickQueryState a pos (pos_2 - retval ) (sum_2 + (Znth pos_2 bit_l 0) ) ) ”
  &&  (IntArray.full bit (n + 1 ) bit_l )
) \/
(
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (pos_2: Z) (sum_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n )) (PreH11 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2 )),
  TT && emp 
|--
  “ (FenwickQueryState a pos (pos_2 - retval ) (sum_2 + (Znth pos_2 bit_l 0) ) ) ”
  &&  “ ((sum_2 + (Znth pos_2 bit_l 0) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (sum_2 + (Znth pos_2 bit_l 0) )) ”
  &&  “ ((pos_2 - retval ) <= pos) ”
  &&  “ (0 <= (pos_2 - retval )) ”
  &&  emp
).

Definition query_entail_wit_2_split_goal_1 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (pos_2: Z) (sum_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n )) (PreH11 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2 )),
  (FenwickQueryState a pos (pos_2 - retval ) (sum_2 + (Znth pos_2 bit_l 0) ) )
.

Definition query_entail_wit_2_split_goal_2 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (pos_2: Z) (sum_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n )) (PreH11 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2 )),
  ((sum_2 + (Znth pos_2 bit_l 0) ) <= INT_MAX)
.

Definition query_entail_wit_2_split_goal_3 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (pos_2: Z) (sum_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n )) (PreH11 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2 )),
  (INT_MIN <= (sum_2 + (Znth pos_2 bit_l 0) ))
.

Definition query_entail_wit_2_split_goal_4 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (pos_2: Z) (sum_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n )) (PreH11 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2 )),
  ((pos_2 - retval ) <= pos)
.

Definition query_entail_wit_2_split_goal_5 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (pos_2: Z) (sum_2: Z) (retval: Z)  (PreH1 : (retval = (FenwickLowbit (pos_2)))) (PreH2 : (pos_2 > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= pos_2)) (PreH6 : (pos_2 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (INT_MIN <= sum_2)) (PreH9 : (sum_2 <= INT_MAX)) (PreH10 : (FenwickRep a bit_l n )) (PreH11 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH12 : (FenwickQueryState a pos pos_2 sum_2 )),
  (0 <= (pos_2 - retval ))
.

Definition query_return_wit_1 :=
(
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (pos_2: Z) (sum_2: Z)  (PreH1 : (pos_2 <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2 )),
  (IntArray.full bit (n + 1 ) bit_l )
|--
  “ (sum_2 = (FenwickPrefixSum (a) (pos))) ”
  &&  (IntArray.full bit (n + 1 ) bit_l )
) \/
(
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (pos_2: Z) (sum_2: Z)  (PreH1 : (pos_2 <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2 )),
  TT && emp 
|--
  “ (sum_2 = (FenwickPrefixSum (a) (pos))) ”
  &&  emp
).

Definition query_return_wit_1_split_goal_1 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (pos: Z) (pos_2: Z) (sum_2: Z)  (PreH1 : (pos_2 <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2 )),
  (sum_2 = (FenwickPrefixSum (a) (pos)))
.

Definition query_partial_solve_wit_1 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (pos_2: Z) (sum_2: Z)  (PreH1 : (pos_2 > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2 )),
  (IntArray.full bit (n + 1 ) bit_l )
|--
  “ (pos_2 > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= pos_2) ”
  &&  “ (pos_2 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (INT_MIN <= sum_2) ”
  &&  “ (sum_2 <= INT_MAX) ”
  &&  “ (FenwickRep a bit_l n ) ”
  &&  “ forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX))) ”
  &&  “ (FenwickQueryState a pos pos_2 sum_2 ) ”
  &&  (((bit + (pos_2 * sizeof(INT)))) # Int  |-> (Znth pos_2 bit_l 0))
  **  (IntArray.missing_i bit pos_2 0 (n + 1 ) bit_l )
.

Definition query_partial_solve_wit_2 :=
forall (a: (@list Z)) (bit_l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (pos_2: Z) (sum_2: Z)  (PreH1 : (pos_2 > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= pos_2)) (PreH5 : (pos_2 <= pos)) (PreH6 : (pos <= n)) (PreH7 : (INT_MIN <= sum_2)) (PreH8 : (sum_2 <= INT_MAX)) (PreH9 : (FenwickRep a bit_l n )) (PreH10 : forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX)))) (PreH11 : (FenwickQueryState a pos pos_2 sum_2 )),
  (IntArray.full bit (n + 1 ) bit_l )
|--
  “ (1 <= pos_2) ”
  &&  “ (pos_2 <= INT_MAX) ”
  &&  “ (pos_2 > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= pos_2) ”
  &&  “ (pos_2 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (INT_MIN <= sum_2) ”
  &&  “ (sum_2 <= INT_MAX) ”
  &&  “ (FenwickRep a bit_l n ) ”
  &&  “ forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX))) ”
  &&  “ (FenwickQueryState a pos pos_2 sum_2 ) ”
  &&  (IntArray.full bit (n + 1 ) bit_l )
.

Module Type VC_Correct.


Axiom proof_of_lowbit_safety_wit_1 : lowbit_safety_wit_1.
Axiom proof_of_lowbit_return_wit_1 : lowbit_return_wit_1.
Axiom proof_of_add_safety_wit_1 : add_safety_wit_1.
Axiom proof_of_add_safety_wit_2 : add_safety_wit_2.
Axiom proof_of_add_entail_wit_1 : add_entail_wit_1.
Axiom proof_of_add_entail_wit_2 : add_entail_wit_2.
Axiom proof_of_add_return_wit_1 : add_return_wit_1.
Axiom proof_of_add_partial_solve_wit_1 : add_partial_solve_wit_1.
Axiom proof_of_add_partial_solve_wit_2 : add_partial_solve_wit_2.
Axiom proof_of_add_partial_solve_wit_3 : add_partial_solve_wit_3.
Axiom proof_of_query_safety_wit_1 : query_safety_wit_1.
Axiom proof_of_query_safety_wit_2 : query_safety_wit_2.
Axiom proof_of_query_safety_wit_3 : query_safety_wit_3.
Axiom proof_of_query_safety_wit_4 : query_safety_wit_4.
Axiom proof_of_query_entail_wit_1 : query_entail_wit_1.
Axiom proof_of_query_entail_wit_2 : query_entail_wit_2.
Axiom proof_of_query_return_wit_1 : query_return_wit_1.
Axiom proof_of_query_partial_solve_wit_1 : query_partial_solve_wit_1.
Axiom proof_of_query_partial_solve_wit_2 : query_partial_solve_wit_2.

End VC_Correct.
