From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (last_numbers: (@list Z)),
HoareFun ([ * i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as values), ((_ as n), ((_ as flat), (_ as lengths)))) =>
  (“ (1 <= ((@Zlength Z) (last_numbers))) ”
  &&  “ (((@Zlength Z) (last_numbers)) <= 1000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (last_numbers)))) -> ((1 <= (Znth i last_numbers 0)) /\ ((Znth i last_numbers 0) <= ((@Zlength Z) (last_numbers))))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  (IntArray.full values n last_numbers )
  **  (IntArray.undef_full flat (n * n ) )
  **  (IntArray.undef_full lengths n )))
  (fun '((_ as values), ((_ as n), ((_ as flat), (_ as lengths)))) retval =>
  (EX (result: (@list (@list Z)))  (lengths_data: (@list Z)) ,
  “ (Spec last_numbers result ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((Znth i lengths_data 0) = ((@Zlength Z) ((Znth i result inhabitant))))) ”
  &&  “ (retval = ((@Zlength Z) ((concat (result))))) ”
  &&  (IntArray.full values n last_numbers )
  **  (IntArray.full flat ((@Zlength Z) ((concat (result)))) (concat (result)) )
  **  (IntArray.undef_seg flat ((@Zlength Z) ((concat (result)))) (n * n ) )
  **  (IntArray.full lengths n lengths_data )))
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
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z)  (PreH1 : (1 <= ((@Zlength Z) (last_numbers)))) (PreH2 : (((@Zlength Z) (last_numbers)) <= 1000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (last_numbers)))) -> ((1 <= (Znth i last_numbers 0)) /\ ((Znth i last_numbers 0) <= ((@Zlength Z) (last_numbers)))))) (PreH4 : (Pre last_numbers )) (PreH5 : (n = ((@Zlength Z) (last_numbers)))),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "depth" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "stack" ) ) 1005 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  (IntArray.full values n last_numbers )
  **  (IntArray.undef_full flat (n * n ) )
  **  (IntArray.undef_full lengths n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z)  (PreH1 : (1 <= ((@Zlength Z) (last_numbers)))) (PreH2 : (((@Zlength Z) (last_numbers)) <= 1000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (last_numbers)))) -> ((1 <= (Znth i last_numbers 0)) /\ ((Znth i last_numbers 0) <= ((@Zlength Z) (last_numbers)))))) (PreH4 : (Pre last_numbers )) (PreH5 : (n = ((@Zlength Z) (last_numbers)))),
  ((( &( "depth" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "stack" ) ) 1005 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  (IntArray.full values n last_numbers )
  **  (IntArray.undef_full flat (n * n ) )
  **  (IntArray.undef_full lengths n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z)  (PreH1 : (1 <= ((@Zlength Z) (last_numbers)))) (PreH2 : (((@Zlength Z) (last_numbers)) <= 1000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (last_numbers)))) -> ((1 <= (Znth i last_numbers 0)) /\ ((Znth i last_numbers 0) <= ((@Zlength Z) (last_numbers)))))) (PreH4 : (Pre last_numbers )) (PreH5 : (n = ((@Zlength Z) (last_numbers)))),
  ((( &( "line" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "depth" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "stack" ) ) 1005 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  (IntArray.full values n last_numbers )
  **  (IntArray.undef_full flat (n * n ) )
  **  (IntArray.undef_full lengths n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (line < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 <= line)) (PreH10 : (line <= n)) (PreH11 : (0 <= depth)) (PreH12 : (depth <= line)) (PreH13 : (depth = ((@Zlength Z) (active)))) (PreH14 : (CurrentItem items line active )) (PreH15 : (BoundedItem n active )) (PreH16 : (total = ((@Zlength Z) (flat_data)))) (PreH17 : (0 <= total)) (PreH18 : (total <= (line * n ))) (PreH19 : (FlatPrefix items line flat_data )) (PreH20 : (LengthsPrefix items line lengths_data )) (PreH21 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  (IntArray.full values n last_numbers )
  **  ((( &( "x" ) )) # Int  |-> (Znth line last_numbers 0))
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : ((Znth line last_numbers 0) = 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Z) (last_numbers)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH7 : (Pre last_numbers )) (PreH8 : (Spec last_numbers items )) (PreH9 : (((@Zlength (@list Z)) (items)) = n)) (PreH10 : (0 <= line)) (PreH11 : (line <= n)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Z) (active)))) (PreH15 : (CurrentItem items line active )) (PreH16 : (BoundedItem n active )) (PreH17 : (total = ((@Zlength Z) (flat_data)))) (PreH18 : (0 <= total)) (PreH19 : (total <= (line * n ))) (PreH20 : (FlatPrefix items line flat_data )) (PreH21 : (LengthsPrefix items line lengths_data )) (PreH22 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  (IntArray.full values n last_numbers )
  **  ((( &( "x" ) )) # Int  |-> (Znth line last_numbers 0))
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : ((Znth line last_numbers 0) = 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Z) (last_numbers)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH7 : (Pre last_numbers )) (PreH8 : (Spec last_numbers items )) (PreH9 : (((@Zlength (@list Z)) (items)) = n)) (PreH10 : (0 <= line)) (PreH11 : (line <= n)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Z) (active)))) (PreH15 : (CurrentItem items line active )) (PreH16 : (BoundedItem n active )) (PreH17 : (total = ((@Zlength Z) (flat_data)))) (PreH18 : (0 <= total)) (PreH19 : (total <= (line * n ))) (PreH20 : (FlatPrefix items line flat_data )) (PreH21 : (LengthsPrefix items line lengths_data )) (PreH22 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  (IntArray.mixed_full ( &( "stack" ) ) 1005 ((@replace_Znth (@option Z)) (depth) (((@Some Z) (1))) (cells)) )
  **  (IntArray.full values n last_numbers )
  **  ((( &( "x" ) )) # Int  |-> (Znth line last_numbers 0))
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ ((depth + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : ((Znth line last_numbers 0) = 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Z) (last_numbers)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH7 : (Pre last_numbers )) (PreH8 : (Spec last_numbers items )) (PreH9 : (((@Zlength (@list Z)) (items)) = n)) (PreH10 : (0 <= line)) (PreH11 : (line <= n)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Z) (active)))) (PreH15 : (CurrentItem items line active )) (PreH16 : (BoundedItem n active )) (PreH17 : (total = ((@Zlength Z) (flat_data)))) (PreH18 : (0 <= total)) (PreH19 : (total <= (line * n ))) (PreH20 : (FlatPrefix items line flat_data )) (PreH21 : (LengthsPrefix items line lengths_data )) (PreH22 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  (IntArray.mixed_full ( &( "stack" ) ) 1005 ((@replace_Znth (@option Z)) (depth) (((@Some Z) (1))) (cells)) )
  **  (IntArray.full values n last_numbers )
  **  ((( &( "x" ) )) # Int  |-> (Znth line last_numbers 0))
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
(
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (depth <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH12 : (x <> 1)) (PreH13 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Z) (active)))) (PreH17 : (PopTarget active target x )) (PreH18 : (BoundedItem n active )) (PreH19 : (total = ((@Zlength Z) (flat_data)))) (PreH20 : (0 <= total)) (PreH21 : (total <= (line * n ))) (PreH22 : (FlatPrefix items line flat_data )) (PreH23 : (LengthsPrefix items line lengths_data )) (PreH24 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH26 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ (((Znth (depth - 1 ) active 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (depth - 1 ) active 0) + 1 )) ”
) \/
(
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (depth <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH12 : (x <> 1)) (PreH13 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Z) (active)))) (PreH17 : (PopTarget active target x )) (PreH18 : (BoundedItem n active )) (PreH19 : (total = ((@Zlength Z) (flat_data)))) (PreH20 : (0 <= total)) (PreH21 : (total <= (line * n ))) (PreH22 : (FlatPrefix items line flat_data )) (PreH23 : (LengthsPrefix items line lengths_data )) (PreH24 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH26 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ (((Znth (depth - 1 ) active 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (depth - 1 ) active 0) + 1 )) ”
).

Definition solver_safety_wit_8_split_goal_1 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (depth <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH12 : (x <> 1)) (PreH13 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Z) (active)))) (PreH17 : (PopTarget active target x )) (PreH18 : (BoundedItem n active )) (PreH19 : (total = ((@Zlength Z) (flat_data)))) (PreH20 : (0 <= total)) (PreH21 : (total <= (line * n ))) (PreH22 : (FlatPrefix items line flat_data )) (PreH23 : (LengthsPrefix items line lengths_data )) (PreH24 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH26 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ (((Znth (depth - 1 ) active 0) + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_8_split_goal_2 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (depth <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH12 : (x <> 1)) (PreH13 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Z) (active)))) (PreH17 : (PopTarget active target x )) (PreH18 : (BoundedItem n active )) (PreH19 : (total = ((@Zlength Z) (flat_data)))) (PreH20 : (0 <= total)) (PreH21 : (total <= (line * n ))) (PreH22 : (FlatPrefix items line flat_data )) (PreH23 : (LengthsPrefix items line lengths_data )) (PreH24 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH26 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ ((INT_MIN) <= ((Znth (depth - 1 ) active 0) + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (depth <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH12 : (x <> 1)) (PreH13 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Z) (active)))) (PreH17 : (PopTarget active target x )) (PreH18 : (BoundedItem n active )) (PreH19 : (total = ((@Zlength Z) (flat_data)))) (PreH20 : (0 <= total)) (PreH21 : (total <= (line * n ))) (PreH22 : (FlatPrefix items line flat_data )) (PreH23 : (LengthsPrefix items line lengths_data )) (PreH24 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH26 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ ((depth - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth - 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (depth <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH12 : (x <> 1)) (PreH13 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Z) (active)))) (PreH17 : (PopTarget active target x )) (PreH18 : (BoundedItem n active )) (PreH19 : (total = ((@Zlength Z) (flat_data)))) (PreH20 : (0 <= total)) (PreH21 : (total <= (line * n ))) (PreH22 : (FlatPrefix items line flat_data )) (PreH23 : (LengthsPrefix items line lengths_data )) (PreH24 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH26 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (depth <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH12 : (x <> 1)) (PreH13 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Z) (active)))) (PreH17 : (PopTarget active target x )) (PreH18 : (BoundedItem n active )) (PreH19 : (total = ((@Zlength Z) (flat_data)))) (PreH20 : (0 <= total)) (PreH21 : (total <= (line * n ))) (PreH22 : (FlatPrefix items line flat_data )) (PreH23 : (LengthsPrefix items line lengths_data )) (PreH24 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH26 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (depth = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH12 : (x <> 1)) (PreH13 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Z) (active)))) (PreH17 : (PopTarget active target x )) (PreH18 : (BoundedItem n active )) (PreH19 : (total = ((@Zlength Z) (flat_data)))) (PreH20 : (0 <= total)) (PreH21 : (total <= (line * n ))) (PreH22 : (FlatPrefix items line flat_data )) (PreH23 : (LengthsPrefix items line lengths_data )) (PreH24 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH26 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ False ”
.

Definition solver_safety_wit_13 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (((Znth (depth - 1 ) active 0) + 1 ) <> x)) (PreH2 : (depth <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Z) (last_numbers)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH7 : (Pre last_numbers )) (PreH8 : (Spec last_numbers items )) (PreH9 : (((@Zlength (@list Z)) (items)) = n)) (PreH10 : (0 < line)) (PreH11 : (line < n)) (PreH12 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH13 : (x <> 1)) (PreH14 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH15 : (1 <= depth)) (PreH16 : (depth <= line)) (PreH17 : (depth = ((@Zlength Z) (active)))) (PreH18 : (PopTarget active target x )) (PreH19 : (BoundedItem n active )) (PreH20 : (total = ((@Zlength Z) (flat_data)))) (PreH21 : (0 <= total)) (PreH22 : (total <= (line * n ))) (PreH23 : (FlatPrefix items line flat_data )) (PreH24 : (LengthsPrefix items line lengths_data )) (PreH25 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH27 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ ((depth - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth - 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (((Znth (depth - 1 ) active 0) + 1 ) <> x)) (PreH2 : (depth <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Z) (last_numbers)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH7 : (Pre last_numbers )) (PreH8 : (Spec last_numbers items )) (PreH9 : (((@Zlength (@list Z)) (items)) = n)) (PreH10 : (0 < line)) (PreH11 : (line < n)) (PreH12 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH13 : (x <> 1)) (PreH14 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH15 : (1 <= depth)) (PreH16 : (depth <= line)) (PreH17 : (depth = ((@Zlength Z) (active)))) (PreH18 : (PopTarget active target x )) (PreH19 : (BoundedItem n active )) (PreH20 : (total = ((@Zlength Z) (flat_data)))) (PreH21 : (0 <= total)) (PreH22 : (total <= (line * n ))) (PreH23 : (FlatPrefix items line flat_data )) (PreH24 : (LengthsPrefix items line lengths_data )) (PreH25 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH27 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (((Znth (depth - 1 ) active 0) + 1 ) = x)) (PreH2 : (depth <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Z) (last_numbers)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH7 : (Pre last_numbers )) (PreH8 : (Spec last_numbers items )) (PreH9 : (((@Zlength (@list Z)) (items)) = n)) (PreH10 : (0 < line)) (PreH11 : (line < n)) (PreH12 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH13 : (x <> 1)) (PreH14 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH15 : (1 <= depth)) (PreH16 : (depth <= line)) (PreH17 : (depth = ((@Zlength Z) (active)))) (PreH18 : (PopTarget active target x )) (PreH19 : (BoundedItem n active )) (PreH20 : (total = ((@Zlength Z) (flat_data)))) (PreH21 : (0 <= total)) (PreH22 : (total <= (line * n ))) (PreH23 : (FlatPrefix items line flat_data )) (PreH24 : (LengthsPrefix items line lengths_data )) (PreH25 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH27 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ ((depth - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth - 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (((Znth (depth - 1 ) active 0) + 1 ) = x)) (PreH2 : (depth <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Z) (last_numbers)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH7 : (Pre last_numbers )) (PreH8 : (Spec last_numbers items )) (PreH9 : (((@Zlength (@list Z)) (items)) = n)) (PreH10 : (0 < line)) (PreH11 : (line < n)) (PreH12 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH13 : (x <> 1)) (PreH14 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH15 : (1 <= depth)) (PreH16 : (depth <= line)) (PreH17 : (depth = ((@Zlength Z) (active)))) (PreH18 : (PopTarget active target x )) (PreH19 : (BoundedItem n active )) (PreH20 : (total = ((@Zlength Z) (flat_data)))) (PreH21 : (0 <= total)) (PreH22 : (total <= (line * n ))) (PreH23 : (FlatPrefix items line flat_data )) (PreH24 : (LengthsPrefix items line lengths_data )) (PreH25 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH27 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_17 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Z) (last_numbers)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH5 : (Pre last_numbers )) (PreH6 : (Spec last_numbers items )) (PreH7 : (((@Zlength (@list Z)) (items)) = n)) (PreH8 : (0 <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1 ))) (PreH13 : (depth = ((@Zlength Z) (active)))) (PreH14 : (BoundedItem n active )) (PreH15 : (total = ((@Zlength Z) (flat_data)))) (PreH16 : (0 <= total)) (PreH17 : (total <= (line * n ))) (PreH18 : (FlatPrefix items line flat_data )) (PreH19 : (LengthsPrefix items line lengths_data )) (PreH20 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.seg lengths 0 (line + 1 ) ((@app Z) (lengths_data) (((@cons Z) (depth) ((@nil Z))))) )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "x" ) )) # Int  |->_)
  **  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_18 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_before: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (i: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Z) (last_numbers)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH5 : (Pre last_numbers )) (PreH6 : (Spec last_numbers items )) (PreH7 : (((@Zlength (@list Z)) (items)) = n)) (PreH8 : (0 <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1 ))) (PreH13 : ((line + 1 ) <= n)) (PreH14 : (depth = ((@Zlength Z) (active)))) (PreH15 : (BoundedItem n active )) (PreH16 : (0 <= i)) (PreH17 : (i < depth)) (PreH18 : (FlatPrefix items line flat_before )) (PreH19 : (flat_data = ((@app Z) (flat_before) (((@sublist Z) (0) (i) (active)))))) (PreH20 : (total = ((@Zlength Z) (flat_data)))) (PreH21 : (0 <= total)) (PreH22 : ((total + (depth - i ) ) <= ((line + 1 ) * n ))) (PreH23 : (((line + 1 ) * n ) <= (n * n ))) (PreH24 : (LengthsPrefix items (line + 1 ) lengths_data )) (PreH25 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH27 : ((Znth i cells inhabitant) = ((@Some Z) ((Znth i active 0))))),
  (IntArray.seg flat 0 (total + 1 ) ((@app Z) (flat_data) (((@cons Z) ((Znth i active 0)) ((@nil Z))))) )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.undef_seg flat (total + 1 ) (n * n ) )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "x" ) )) # Int  |->_)
  **  (IntArray.full values n last_numbers )
  **  (IntArray.seg lengths 0 (line + 1 ) lengths_data )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
|--
  “ ((total + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_before: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (i: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Z) (last_numbers)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH5 : (Pre last_numbers )) (PreH6 : (Spec last_numbers items )) (PreH7 : (((@Zlength (@list Z)) (items)) = n)) (PreH8 : (0 <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1 ))) (PreH13 : ((line + 1 ) <= n)) (PreH14 : (depth = ((@Zlength Z) (active)))) (PreH15 : (BoundedItem n active )) (PreH16 : (0 <= i)) (PreH17 : (i < depth)) (PreH18 : (FlatPrefix items line flat_before )) (PreH19 : (flat_data = ((@app Z) (flat_before) (((@sublist Z) (0) (i) (active)))))) (PreH20 : (total = ((@Zlength Z) (flat_data)))) (PreH21 : (0 <= total)) (PreH22 : ((total + (depth - i ) ) <= ((line + 1 ) * n ))) (PreH23 : (((line + 1 ) * n ) <= (n * n ))) (PreH24 : (LengthsPrefix items (line + 1 ) lengths_data )) (PreH25 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH27 : ((Znth i cells inhabitant) = ((@Some Z) ((Znth i active 0))))),
  (IntArray.seg flat 0 (total + 1 ) ((@app Z) (flat_data) (((@cons Z) ((Znth i active 0)) ((@nil Z))))) )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.undef_seg flat (total + 1 ) (n * n ) )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "x" ) )) # Int  |->_)
  **  (IntArray.full values n last_numbers )
  **  (IntArray.seg lengths 0 (line + 1 ) lengths_data )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_before: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (i: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Z) (last_numbers)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH5 : (Pre last_numbers )) (PreH6 : (Spec last_numbers items )) (PreH7 : (((@Zlength (@list Z)) (items)) = n)) (PreH8 : (0 <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1 ))) (PreH13 : ((line + 1 ) <= n)) (PreH14 : (depth = ((@Zlength Z) (active)))) (PreH15 : (BoundedItem n active )) (PreH16 : (0 <= i)) (PreH17 : (i < depth)) (PreH18 : (FlatPrefix items line flat_before )) (PreH19 : (flat_data = ((@app Z) (flat_before) (((@sublist Z) (0) (i) (active)))))) (PreH20 : (total = ((@Zlength Z) (flat_data)))) (PreH21 : (0 <= total)) (PreH22 : ((total + (depth - i ) ) <= ((line + 1 ) * n ))) (PreH23 : (((line + 1 ) * n ) <= (n * n ))) (PreH24 : (LengthsPrefix items (line + 1 ) lengths_data )) (PreH25 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH27 : ((Znth i cells inhabitant) = ((@Some Z) ((Znth i active 0))))),
  (IntArray.seg flat 0 (total + 1 ) ((@app Z) (flat_data) (((@cons Z) ((Znth i active 0)) ((@nil Z))))) )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.undef_seg flat (total + 1 ) (n * n ) )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> (total + 1 ))
  **  ((( &( "x" ) )) # Int  |->_)
  **  (IntArray.full values n last_numbers )
  **  (IntArray.seg lengths 0 (line + 1 ) lengths_data )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_before: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (i: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Z) (last_numbers)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH5 : (Pre last_numbers )) (PreH6 : (Spec last_numbers items )) (PreH7 : (((@Zlength (@list Z)) (items)) = n)) (PreH8 : (0 <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1 ))) (PreH13 : ((line + 1 ) <= n)) (PreH14 : (depth = ((@Zlength Z) (active)))) (PreH15 : (BoundedItem n active )) (PreH16 : (0 <= i)) (PreH17 : (i < depth)) (PreH18 : (FlatPrefix items line flat_before )) (PreH19 : (flat_data = ((@app Z) (flat_before) (((@sublist Z) (0) (i) (active)))))) (PreH20 : (total = ((@Zlength Z) (flat_data)))) (PreH21 : (0 <= total)) (PreH22 : ((total + (depth - i ) ) <= ((line + 1 ) * n ))) (PreH23 : (((line + 1 ) * n ) <= (n * n ))) (PreH24 : (LengthsPrefix items (line + 1 ) lengths_data )) (PreH25 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH27 : ((Znth i cells inhabitant) = ((@Some Z) ((Znth i active 0))))),
  (IntArray.seg flat 0 (total + 1 ) ((@app Z) (flat_data) (((@cons Z) ((Znth i active 0)) ((@nil Z))))) )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.undef_seg flat (total + 1 ) (n * n ) )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> (total + 1 ))
  **  ((( &( "x" ) )) # Int  |->_)
  **  (IntArray.full values n last_numbers )
  **  (IntArray.seg lengths 0 (line + 1 ) lengths_data )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_before: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (i: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (i >= depth)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 <= line)) (PreH10 : (line < n)) (PreH11 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH12 : (1 <= depth)) (PreH13 : (depth <= (line + 1 ))) (PreH14 : ((line + 1 ) <= n)) (PreH15 : (depth = ((@Zlength Z) (active)))) (PreH16 : (BoundedItem n active )) (PreH17 : (0 <= i)) (PreH18 : (i <= depth)) (PreH19 : (FlatPrefix items line flat_before )) (PreH20 : (flat_data = ((@app Z) (flat_before) (((@sublist Z) (0) (i) (active)))))) (PreH21 : (total = ((@Zlength Z) (flat_data)))) (PreH22 : (0 <= total)) (PreH23 : ((total + (depth - i ) ) <= ((line + 1 ) * n ))) (PreH24 : (((line + 1 ) * n ) <= (n * n ))) (PreH25 : (LengthsPrefix items (line + 1 ) lengths_data )) (PreH26 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 (line + 1 ) lengths_data )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
|--
  “ ((line + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (line + 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_before: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (i: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (i >= depth)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 <= line)) (PreH10 : (line < n)) (PreH11 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH12 : (1 <= depth)) (PreH13 : (depth <= (line + 1 ))) (PreH14 : ((line + 1 ) <= n)) (PreH15 : (depth = ((@Zlength Z) (active)))) (PreH16 : (BoundedItem n active )) (PreH17 : (0 <= i)) (PreH18 : (i <= depth)) (PreH19 : (FlatPrefix items line flat_before )) (PreH20 : (flat_data = ((@app Z) (flat_before) (((@sublist Z) (0) (i) (active)))))) (PreH21 : (total = ((@Zlength Z) (flat_data)))) (PreH22 : (0 <= total)) (PreH23 : ((total + (depth - i ) ) <= ((line + 1 ) * n ))) (PreH24 : (((line + 1 ) * n ) <= (n * n ))) (PreH25 : (LengthsPrefix items (line + 1 ) lengths_data )) (PreH26 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "flat" ) )) # Ptr  |-> flat)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "line" ) )) # Int  |-> line)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 (line + 1 ) lengths_data )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z)  `(Inhabited (@option Z)) (PreH1 : (1 <= ((@Zlength Z) (last_numbers)))) (PreH2 : (((@Zlength Z) (last_numbers)) <= 1000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (last_numbers)))) -> ((1 <= (Znth i last_numbers 0)) /\ ((Znth i last_numbers 0) <= ((@Zlength Z) (last_numbers)))))) (PreH4 : (Pre last_numbers )) (PreH5 : (n = ((@Zlength Z) (last_numbers)))),
  (IntArray.undef_full ( &( "stack" ) ) 1005 )
  **  (IntArray.full values n last_numbers )
  **  (IntArray.undef_full flat (n * n ) )
  **  (IntArray.undef_full lengths n )
|--
  EX (items: (@list (@list Z)))  (cells: (@list (@option Z)))  (active: (@list Z))  (flat_data: (@list Z))  (lengths_data: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items ) ”
  &&  “ (((@Zlength (@list Z)) (items)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = ((@Zlength Z) (active))) ”
  &&  “ (CurrentItem items 0 active ) ”
  &&  “ (BoundedItem n active ) ”
  &&  “ (0 = ((@Zlength Z) (flat_data))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (0 * n )) ”
  &&  “ (FlatPrefix items 0 flat_data ) ”
  &&  “ (LengthsPrefix items 0 lengths_data ) ”
  &&  “ (((@Zlength (@option Z)) (cells)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0))))) ”
  &&  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 0 flat_data )
  **  (IntArray.undef_seg flat 0 (n * n ) )
  **  (IntArray.seg lengths 0 0 lengths_data )
  **  (IntArray.undef_seg lengths 0 n )
) \/
(
forall (last_numbers: (@list Z)) (n: Z)  `(Inhabited (@option Z)) (PreH1 : (1 <= ((@Zlength Z) (last_numbers)))) (PreH2 : (((@Zlength Z) (last_numbers)) <= 1000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (last_numbers)))) -> ((1 <= (Znth i last_numbers 0)) /\ ((Znth i last_numbers 0) <= ((@Zlength Z) (last_numbers)))))) (PreH4 : (Pre last_numbers )) (PreH5 : (n = ((@Zlength Z) (last_numbers)))),
  (IntArray.undef_full ( &( "stack" ) ) 1005 )
|--
  EX (items: (@list (@list Z)))  (cells: (@list (@option Z)))  (active: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items ) ”
  &&  “ (((@Zlength (@list Z)) (items)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = ((@Zlength Z) (active))) ”
  &&  “ (CurrentItem items 0 active ) ”
  &&  “ (BoundedItem n active ) ”
  &&  “ (0 = ((@Zlength Z) ((@nil Z)))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (0 * n )) ”
  &&  “ (FlatPrefix items 0 (@nil Z) ) ”
  &&  “ (LengthsPrefix items 0 (@nil Z) ) ”
  &&  “ (((@Zlength (@option Z)) (cells)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0))))) ”
  &&  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
).

Definition solver_entail_wit_2 :=
(
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : ((Znth line last_numbers 0) <> 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Z) (last_numbers)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH7 : (Pre last_numbers )) (PreH8 : (Spec last_numbers items )) (PreH9 : (((@Zlength (@list Z)) (items)) = n)) (PreH10 : (0 <= line)) (PreH11 : (line <= n)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Z) (active)))) (PreH15 : (CurrentItem items line active )) (PreH16 : (BoundedItem n active )) (PreH17 : (total = ((@Zlength Z) (flat_data)))) (PreH18 : (0 <= total)) (PreH19 : (total <= (line * n ))) (PreH20 : (FlatPrefix items line flat_data )) (PreH21 : (LengthsPrefix items line lengths_data )) (PreH22 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  EX (items_2: (@list (@list Z)))  (cells_2: (@list (@option Z)))  (active_2: (@list Z))  (target: (@list Z))  (flat_data_2: (@list Z))  (lengths_data_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = n) ”
  &&  “ (0 < line) ”
  &&  “ (line < n) ”
  &&  “ ((Znth line last_numbers 0) = ((@Znth Z) (line) (last_numbers) (0))) ”
  &&  “ ((Znth line last_numbers 0) <> 1) ”
  &&  “ (target = ((@Znth (@list Z)) (line) (items_2) ((@nil Z)))) ”
  &&  “ (1 <= depth) ”
  &&  “ (depth <= line) ”
  &&  “ (depth = ((@Zlength Z) (active_2))) ”
  &&  “ (PopTarget active_2 target (Znth line last_numbers 0) ) ”
  &&  “ (BoundedItem n active_2 ) ”
  &&  “ (total = ((@Zlength Z) (flat_data_2))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (line * n )) ”
  &&  “ (FlatPrefix items_2 line flat_data_2 ) ”
  &&  “ (LengthsPrefix items_2 line lengths_data_2 ) ”
  &&  “ (((@Zlength (@option Z)) (cells_2)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells_2 inhabitant) = ((@Some Z) ((Znth k active_2 0))))) ”
  &&  “ ((Znth (depth - 1 ) cells_2 inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active_2 0)))) ”
  &&  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active_2 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells_2 )
  **  (IntArray.seg flat 0 total flat_data_2 )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data_2 )
  **  (IntArray.undef_seg lengths line n )
) \/
(
forall (last_numbers: (@list Z)) (n: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : ((Znth line last_numbers 0) <> 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Z) (last_numbers)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH7 : (Pre last_numbers )) (PreH8 : (Spec last_numbers items )) (PreH9 : (((@Zlength (@list Z)) (items)) = n)) (PreH10 : (0 <= line)) (PreH11 : (line <= n)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Z) (active)))) (PreH15 : (CurrentItem items line active )) (PreH16 : (BoundedItem n active )) (PreH17 : (total = ((@Zlength Z) (flat_data)))) (PreH18 : (0 <= total)) (PreH19 : (total <= (line * n ))) (PreH20 : (FlatPrefix items line flat_data )) (PreH21 : (LengthsPrefix items line lengths_data )) (PreH22 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
|--
  EX (items_2: (@list (@list Z)))  (cells_2: (@list (@option Z)))  (active_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = n) ”
  &&  “ (0 < line) ”
  &&  “ (line < n) ”
  &&  “ ((Znth line last_numbers 0) = ((@Znth Z) (line) (last_numbers) (0))) ”
  &&  “ ((Znth line last_numbers 0) <> 1) ”
  &&  “ (1 <= depth) ”
  &&  “ (depth <= line) ”
  &&  “ (depth = ((@Zlength Z) (active_2))) ”
  &&  “ (PopTarget active_2 ((@Znth (@list Z)) (line) (items_2) ((@nil Z))) (Znth line last_numbers 0) ) ”
  &&  “ (BoundedItem n active_2 ) ”
  &&  “ (total = ((@Zlength Z) (flat_data))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (line * n )) ”
  &&  “ (FlatPrefix items_2 line flat_data ) ”
  &&  “ (LengthsPrefix items_2 line lengths_data ) ”
  &&  “ (((@Zlength (@option Z)) (cells_2)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells_2 inhabitant) = ((@Some Z) ((Znth k active_2 0))))) ”
  &&  “ ((Znth (depth - 1 ) cells_2 inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active_2 0)))) ”
  &&  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active_2 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells_2 )
).

Definition solver_entail_wit_3_1 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (depth = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH12 : (x <> 1)) (PreH13 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Z) (active)))) (PreH17 : (PopTarget active target x )) (PreH18 : (BoundedItem n active )) (PreH19 : (total = ((@Zlength Z) (flat_data)))) (PreH20 : (0 <= total)) (PreH21 : (total <= (line * n ))) (PreH22 : (FlatPrefix items line flat_data )) (PreH23 : (LengthsPrefix items line lengths_data )) (PreH24 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH26 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ (((Znth (depth - 1 ) active 0) + 1 ) = x) ”
  &&  “ (depth <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items ) ”
  &&  “ (((@Zlength (@list Z)) (items)) = n) ”
  &&  “ (0 < line) ”
  &&  “ (line < n) ”
  &&  “ (x = ((@Znth Z) (line) (last_numbers) (0))) ”
  &&  “ (x <> 1) ”
  &&  “ (target = ((@Znth (@list Z)) (line) (items) ((@nil Z)))) ”
  &&  “ (1 <= depth) ”
  &&  “ (depth <= line) ”
  &&  “ (depth = ((@Zlength Z) (active))) ”
  &&  “ (PopTarget active target x ) ”
  &&  “ (BoundedItem n active ) ”
  &&  “ (total = ((@Zlength Z) (flat_data))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (line * n )) ”
  &&  “ (FlatPrefix items line flat_data ) ”
  &&  “ (LengthsPrefix items line lengths_data ) ”
  &&  “ (((@Zlength (@option Z)) (cells)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0))))) ”
  &&  “ ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0)))) ”
  &&  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
.

Definition solver_entail_wit_3_2 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (((Znth (depth - 1 ) active 0) + 1 ) = x)) (PreH2 : (depth <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Z) (last_numbers)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH7 : (Pre last_numbers )) (PreH8 : (Spec last_numbers items )) (PreH9 : (((@Zlength (@list Z)) (items)) = n)) (PreH10 : (0 < line)) (PreH11 : (line < n)) (PreH12 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH13 : (x <> 1)) (PreH14 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH15 : (1 <= depth)) (PreH16 : (depth <= line)) (PreH17 : (depth = ((@Zlength Z) (active)))) (PreH18 : (PopTarget active target x )) (PreH19 : (BoundedItem n active )) (PreH20 : (total = ((@Zlength Z) (flat_data)))) (PreH21 : (0 <= total)) (PreH22 : (total <= (line * n ))) (PreH23 : (FlatPrefix items line flat_data )) (PreH24 : (LengthsPrefix items line lengths_data )) (PreH25 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH27 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ (((Znth (depth - 1 ) active 0) + 1 ) = x) ”
  &&  “ (depth <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items ) ”
  &&  “ (((@Zlength (@list Z)) (items)) = n) ”
  &&  “ (0 < line) ”
  &&  “ (line < n) ”
  &&  “ (x = ((@Znth Z) (line) (last_numbers) (0))) ”
  &&  “ (x <> 1) ”
  &&  “ (target = ((@Znth (@list Z)) (line) (items) ((@nil Z)))) ”
  &&  “ (1 <= depth) ”
  &&  “ (depth <= line) ”
  &&  “ (depth = ((@Zlength Z) (active))) ”
  &&  “ (PopTarget active target x ) ”
  &&  “ (BoundedItem n active ) ”
  &&  “ (total = ((@Zlength Z) (flat_data))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (line * n )) ”
  &&  “ (FlatPrefix items line flat_data ) ”
  &&  “ (LengthsPrefix items line lengths_data ) ”
  &&  “ (((@Zlength (@option Z)) (cells)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0))))) ”
  &&  “ ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0)))) ”
  &&  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
.

Definition solver_entail_wit_4 :=
(
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (((Znth (depth - 1 ) active 0) + 1 ) <> x)) (PreH2 : (depth <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Z) (last_numbers)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH7 : (Pre last_numbers )) (PreH8 : (Spec last_numbers items )) (PreH9 : (((@Zlength (@list Z)) (items)) = n)) (PreH10 : (0 < line)) (PreH11 : (line < n)) (PreH12 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH13 : (x <> 1)) (PreH14 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH15 : (1 <= depth)) (PreH16 : (depth <= line)) (PreH17 : (depth = ((@Zlength Z) (active)))) (PreH18 : (PopTarget active target x )) (PreH19 : (BoundedItem n active )) (PreH20 : (total = ((@Zlength Z) (flat_data)))) (PreH21 : (0 <= total)) (PreH22 : (total <= (line * n ))) (PreH23 : (FlatPrefix items line flat_data )) (PreH24 : (LengthsPrefix items line lengths_data )) (PreH25 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH27 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  EX (items_2: (@list (@list Z)))  (cells_2: (@list (@option Z)))  (active_2: (@list Z))  (target_2: (@list Z))  (flat_data_2: (@list Z))  (lengths_data_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = n) ”
  &&  “ (0 < line) ”
  &&  “ (line < n) ”
  &&  “ (x = ((@Znth Z) (line) (last_numbers) (0))) ”
  &&  “ (x <> 1) ”
  &&  “ (target_2 = ((@Znth (@list Z)) (line) (items_2) ((@nil Z)))) ”
  &&  “ (1 <= (depth - 1 )) ”
  &&  “ ((depth - 1 ) <= line) ”
  &&  “ ((depth - 1 ) = ((@Zlength Z) (active_2))) ”
  &&  “ (PopTarget active_2 target_2 x ) ”
  &&  “ (BoundedItem n active_2 ) ”
  &&  “ (total = ((@Zlength Z) (flat_data_2))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (line * n )) ”
  &&  “ (FlatPrefix items_2 line flat_data_2 ) ”
  &&  “ (LengthsPrefix items_2 line lengths_data_2 ) ”
  &&  “ (((@Zlength (@option Z)) (cells_2)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (depth - 1 ))) -> ((Znth k cells_2 inhabitant) = ((@Some Z) ((Znth k active_2 0))))) ”
  &&  “ ((Znth ((depth - 1 ) - 1 ) cells_2 inhabitant) = ((@Some Z) ((Znth ((depth - 1 ) - 1 ) active_2 0)))) ”
  &&  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + (((depth - 1 ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth ((depth - 1 ) - 1 ) active_2 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) ((depth - 1 ) - 1 ) 0 1005 cells_2 )
  **  (IntArray.seg flat 0 total flat_data_2 )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data_2 )
  **  (IntArray.undef_seg lengths line n )
) \/
(
forall (last_numbers: (@list Z)) (n: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : ((Znth (depth - 1 ) active 0) <= INT_MAX)) (PreH2 : ((Znth (depth - 1 ) active 0) >= INT_MIN)) (PreH3 : (((Znth (depth - 1 ) active 0) + 1 ) <> x)) (PreH4 : (depth <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (n = ((@Zlength Z) (last_numbers)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH9 : (Pre last_numbers )) (PreH10 : (Spec last_numbers items )) (PreH11 : (((@Zlength (@list Z)) (items)) = n)) (PreH12 : (0 < line)) (PreH13 : (line < n)) (PreH14 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH15 : (x <> 1)) (PreH16 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH17 : (1 <= depth)) (PreH18 : (depth <= line)) (PreH19 : (depth = ((@Zlength Z) (active)))) (PreH20 : (PopTarget active target x )) (PreH21 : (BoundedItem n active )) (PreH22 : (total = ((@Zlength Z) (flat_data)))) (PreH23 : (0 <= total)) (PreH24 : (total <= (line * n ))) (PreH25 : (FlatPrefix items line flat_data )) (PreH26 : (LengthsPrefix items line lengths_data )) (PreH27 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH29 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
|--
  EX (items_2: (@list (@list Z)))  (cells_2: (@list (@option Z)))  (active_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = n) ”
  &&  “ (0 < line) ”
  &&  “ (line < n) ”
  &&  “ (x = ((@Znth Z) (line) (last_numbers) (0))) ”
  &&  “ (x <> 1) ”
  &&  “ (1 <= (depth - 1 )) ”
  &&  “ ((depth - 1 ) <= line) ”
  &&  “ ((depth - 1 ) = ((@Zlength Z) (active_2))) ”
  &&  “ (PopTarget active_2 ((@Znth (@list Z)) (line) (items_2) ((@nil Z))) x ) ”
  &&  “ (BoundedItem n active_2 ) ”
  &&  “ (total = ((@Zlength Z) (flat_data))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (line * n )) ”
  &&  “ (FlatPrefix items_2 line flat_data ) ”
  &&  “ (LengthsPrefix items_2 line lengths_data ) ”
  &&  “ (((@Zlength (@option Z)) (cells_2)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (depth - 1 ))) -> ((Znth k cells_2 inhabitant) = ((@Some Z) ((Znth k active_2 0))))) ”
  &&  “ ((Znth ((depth - 1 ) - 1 ) cells_2 inhabitant) = ((@Some Z) ((Znth ((depth - 1 ) - 1 ) active_2 0)))) ”
  &&  (((( &( "stack" ) ) + (((depth - 1 ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth ((depth - 1 ) - 1 ) active_2 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) ((depth - 1 ) - 1 ) 0 1005 cells_2 )
).

Definition solver_entail_wit_5_1 :=
(
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : ((Znth line last_numbers 0) = 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Z) (last_numbers)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH7 : (Pre last_numbers )) (PreH8 : (Spec last_numbers items )) (PreH9 : (((@Zlength (@list Z)) (items)) = n)) (PreH10 : (0 <= line)) (PreH11 : (line <= n)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Z) (active)))) (PreH15 : (CurrentItem items line active )) (PreH16 : (BoundedItem n active )) (PreH17 : (total = ((@Zlength Z) (flat_data)))) (PreH18 : (0 <= total)) (PreH19 : (total <= (line * n ))) (PreH20 : (FlatPrefix items line flat_data )) (PreH21 : (LengthsPrefix items line lengths_data )) (PreH22 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  (IntArray.mixed_full ( &( "stack" ) ) 1005 ((@replace_Znth (@option Z)) (depth) (((@Some Z) (1))) (cells)) )
  **  (IntArray.full values n last_numbers )
  **  ((( &( "x" ) )) # Int  |-> (Znth line last_numbers 0))
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  EX (items_2: (@list (@list Z)))  (cells_2: (@list (@option Z)))  (active_2: (@list Z))  (flat_data_2: (@list Z))  (lengths_data_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = n) ”
  &&  “ (0 <= line) ”
  &&  “ (line < n) ”
  &&  “ (active_2 = ((@Znth (@list Z)) (line) (items_2) ((@nil Z)))) ”
  &&  “ (1 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= (line + 1 )) ”
  &&  “ ((depth + 1 ) = ((@Zlength Z) (active_2))) ”
  &&  “ (BoundedItem n active_2 ) ”
  &&  “ (total = ((@Zlength Z) (flat_data_2))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (line * n )) ”
  &&  “ (FlatPrefix items_2 line flat_data_2 ) ”
  &&  “ (LengthsPrefix items_2 line lengths_data_2 ) ”
  &&  “ (((@Zlength (@option Z)) (cells_2)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (depth + 1 ))) -> ((Znth k cells_2 inhabitant) = ((@Some Z) ((Znth k active_2 0))))) ”
  &&  ((( &( "x" ) )) # Int  |->_)
  **  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells_2 )
  **  (IntArray.seg flat 0 total flat_data_2 )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data_2 )
  **  (IntArray.undef_seg lengths line n )
) \/
(
forall (last_numbers: (@list Z)) (n: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : ((Znth line last_numbers 0) = 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Z) (last_numbers)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH7 : (Pre last_numbers )) (PreH8 : (Spec last_numbers items )) (PreH9 : (((@Zlength (@list Z)) (items)) = n)) (PreH10 : (0 <= line)) (PreH11 : (line <= n)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Z) (active)))) (PreH15 : (CurrentItem items line active )) (PreH16 : (BoundedItem n active )) (PreH17 : (total = ((@Zlength Z) (flat_data)))) (PreH18 : (0 <= total)) (PreH19 : (total <= (line * n ))) (PreH20 : (FlatPrefix items line flat_data )) (PreH21 : (LengthsPrefix items line lengths_data )) (PreH22 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  TT && emp 
|--
  EX (items_2: (@list (@list Z))) ,
  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = ((@Zlength Z) (last_numbers))) ”
  &&  “ (1 <= (((@Zlength Z) (active)) + 1 )) ”
  &&  “ ((((@Zlength Z) (active)) + 1 ) <= (line + 1 )) ”
  &&  “ ((((@Zlength Z) (active)) + 1 ) = ((@Zlength Z) (((@Znth (@list Z)) (line) (items_2) ((@nil Z)))))) ”
  &&  “ (BoundedItem ((@Zlength Z) (last_numbers)) ((@Znth (@list Z)) (line) (items_2) ((@nil Z))) ) ”
  &&  “ (FlatPrefix items_2 line flat_data ) ”
  &&  “ (LengthsPrefix items_2 line lengths_data ) ”
  &&  “ (((@Zlength (@option Z)) (((@replace_Znth (@option Z)) (((@Zlength Z) (active))) (((@Some Z) (1))) (cells)))) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (((@Zlength Z) (active)) + 1 ))) -> ((Znth k ((@replace_Znth (@option Z)) (((@Zlength Z) (active))) (((@Some Z) (1))) (cells)) inhabitant) = ((@Some Z) ((Znth k ((@Znth (@list Z)) (line) (items_2) ((@nil Z))) 0))))) ”
  &&  emp
).

Definition solver_entail_wit_5_2 :=
(
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (((Znth (depth - 1 ) active 0) + 1 ) = x)) (PreH2 : (depth <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Z) (last_numbers)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH7 : (Pre last_numbers )) (PreH8 : (Spec last_numbers items )) (PreH9 : (((@Zlength (@list Z)) (items)) = n)) (PreH10 : (0 < line)) (PreH11 : (line < n)) (PreH12 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH13 : (x <> 1)) (PreH14 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH15 : (1 <= depth)) (PreH16 : (depth <= line)) (PreH17 : (depth = ((@Zlength Z) (active)))) (PreH18 : (PopTarget active target x )) (PreH19 : (BoundedItem n active )) (PreH20 : (total = ((@Zlength Z) (flat_data)))) (PreH21 : (0 <= total)) (PreH22 : (total <= (line * n ))) (PreH23 : (FlatPrefix items line flat_data )) (PreH24 : (LengthsPrefix items line lengths_data )) (PreH25 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH27 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> x)
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  EX (items_2: (@list (@list Z)))  (cells_2: (@list (@option Z)))  (active_2: (@list Z))  (flat_data_2: (@list Z))  (lengths_data_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = n) ”
  &&  “ (0 <= line) ”
  &&  “ (line < n) ”
  &&  “ (active_2 = ((@Znth (@list Z)) (line) (items_2) ((@nil Z)))) ”
  &&  “ (1 <= depth) ”
  &&  “ (depth <= (line + 1 )) ”
  &&  “ (depth = ((@Zlength Z) (active_2))) ”
  &&  “ (BoundedItem n active_2 ) ”
  &&  “ (total = ((@Zlength Z) (flat_data_2))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (line * n )) ”
  &&  “ (FlatPrefix items_2 line flat_data_2 ) ”
  &&  “ (LengthsPrefix items_2 line lengths_data_2 ) ”
  &&  “ (((@Zlength (@option Z)) (cells_2)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells_2 inhabitant) = ((@Some Z) ((Znth k active_2 0))))) ”
  &&  ((( &( "x" ) )) # Int  |->_)
  **  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells_2 )
  **  (IntArray.seg flat 0 total flat_data_2 )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data_2 )
  **  (IntArray.undef_seg lengths line n )
) \/
(
forall (last_numbers: (@list Z)) (n: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (target: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (x: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (((Znth (depth - 1 ) active 0) + 1 ) = x)) (PreH4 : (depth <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (n = ((@Zlength Z) (last_numbers)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH9 : (Pre last_numbers )) (PreH10 : (Spec last_numbers items )) (PreH11 : (((@Zlength (@list Z)) (items)) = n)) (PreH12 : (0 < line)) (PreH13 : (line < n)) (PreH14 : (x = ((@Znth Z) (line) (last_numbers) (0)))) (PreH15 : (x <> 1)) (PreH16 : (target = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH17 : (1 <= depth)) (PreH18 : (depth <= line)) (PreH19 : (depth = ((@Zlength Z) (active)))) (PreH20 : (PopTarget active target x )) (PreH21 : (BoundedItem n active )) (PreH22 : (total = ((@Zlength Z) (flat_data)))) (PreH23 : (0 <= total)) (PreH24 : (total <= (line * n ))) (PreH25 : (FlatPrefix items line flat_data )) (PreH26 : (LengthsPrefix items line lengths_data )) (PreH27 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH29 : ((Znth (depth - 1 ) cells inhabitant) = ((@Some Z) ((Znth (depth - 1 ) active 0))))),
  (((( &( "stack" ) ) + ((depth - 1 ) * sizeof(INT)))) # Int  |-> x)
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) (depth - 1 ) 0 1005 cells )
|--
  EX (items_2: (@list (@list Z)))  (cells_2: (@list (@option Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = n) ”
  &&  “ (0 <= line) ”
  &&  “ (line < n) ”
  &&  “ (1 <= depth) ”
  &&  “ (depth <= (line + 1 )) ”
  &&  “ (depth = ((@Zlength Z) (((@Znth (@list Z)) (line) (items_2) ((@nil Z)))))) ”
  &&  “ (BoundedItem n ((@Znth (@list Z)) (line) (items_2) ((@nil Z))) ) ”
  &&  “ (total = ((@Zlength Z) (flat_data))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (line * n )) ”
  &&  “ (FlatPrefix items_2 line flat_data ) ”
  &&  “ (LengthsPrefix items_2 line lengths_data ) ”
  &&  “ (((@Zlength (@option Z)) (cells_2)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells_2 inhabitant) = ((@Some Z) ((Znth k ((@Znth (@list Z)) (line) (items_2) ((@nil Z))) 0))))) ”
  &&  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells_2 )
).

Definition solver_entail_wit_6 :=
(
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Z) (last_numbers)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH5 : (Pre last_numbers )) (PreH6 : (Spec last_numbers items )) (PreH7 : (((@Zlength (@list Z)) (items)) = n)) (PreH8 : (0 <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1 ))) (PreH13 : (depth = ((@Zlength Z) (active)))) (PreH14 : (BoundedItem n active )) (PreH15 : (total = ((@Zlength Z) (flat_data)))) (PreH16 : (0 <= total)) (PreH17 : (total <= (line * n ))) (PreH18 : (FlatPrefix items line flat_data )) (PreH19 : (LengthsPrefix items line lengths_data )) (PreH20 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  (IntArray.seg lengths 0 (line + 1 ) ((@app Z) (lengths_data) (((@cons Z) (depth) ((@nil Z))))) )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
  **  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
|--
  EX (items_2: (@list (@list Z)))  (cells_2: (@list (@option Z)))  (active_2: (@list Z))  (flat_before: (@list Z))  (flat_data_2: (@list Z))  (lengths_data_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = n) ”
  &&  “ (0 <= line) ”
  &&  “ (line < n) ”
  &&  “ (active_2 = ((@Znth (@list Z)) (line) (items_2) ((@nil Z)))) ”
  &&  “ (1 <= depth) ”
  &&  “ (depth <= (line + 1 )) ”
  &&  “ ((line + 1 ) <= n) ”
  &&  “ (depth = ((@Zlength Z) (active_2))) ”
  &&  “ (BoundedItem n active_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= depth) ”
  &&  “ (FlatPrefix items_2 line flat_before ) ”
  &&  “ (flat_data_2 = ((@app Z) (flat_before) (((@sublist Z) (0) (0) (active_2))))) ”
  &&  “ (total = ((@Zlength Z) (flat_data_2))) ”
  &&  “ (0 <= total) ”
  &&  “ ((total + (depth - 0 ) ) <= ((line + 1 ) * n )) ”
  &&  “ (((line + 1 ) * n ) <= (n * n )) ”
  &&  “ (LengthsPrefix items_2 (line + 1 ) lengths_data_2 ) ”
  &&  “ (((@Zlength (@option Z)) (cells_2)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells_2 inhabitant) = ((@Some Z) ((Znth k active_2 0))))) ”
  &&  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells_2 )
  **  (IntArray.seg flat 0 total flat_data_2 )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 (line + 1 ) lengths_data_2 )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
) \/
(
forall (last_numbers: (@list Z)) (n: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Z) (last_numbers)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH5 : (Pre last_numbers )) (PreH6 : (Spec last_numbers items )) (PreH7 : (((@Zlength (@list Z)) (items)) = n)) (PreH8 : (0 <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1 ))) (PreH13 : (depth = ((@Zlength Z) (active)))) (PreH14 : (BoundedItem n active )) (PreH15 : (total = ((@Zlength Z) (flat_data)))) (PreH16 : (0 <= total)) (PreH17 : (total <= (line * n ))) (PreH18 : (FlatPrefix items line flat_data )) (PreH19 : (LengthsPrefix items line lengths_data )) (PreH20 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  TT && emp 
|--
  EX (items_2: (@list (@list Z)))  (flat_before: (@list Z)) ,
  “ (flat_data = ((@app Z) (flat_before) (((@sublist Z) (0) (0) (((@Znth (@list Z)) (line) (items_2) ((@nil Z)))))))) ”
  &&  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = ((@Zlength Z) (last_numbers))) ”
  &&  “ ((line + 1 ) <= ((@Zlength Z) (last_numbers))) ”
  &&  “ (((@Zlength Z) (active)) = ((@Zlength Z) (((@Znth (@list Z)) (line) (items_2) ((@nil Z)))))) ”
  &&  “ (BoundedItem ((@Zlength Z) (last_numbers)) ((@Znth (@list Z)) (line) (items_2) ((@nil Z))) ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (active))) ”
  &&  “ (FlatPrefix items_2 line flat_before ) ”
  &&  “ (((@Zlength Z) (flat_data)) = ((@Zlength Z) (((@app Z) (flat_before) (((@sublist Z) (0) (0) (((@Znth (@list Z)) (line) (items_2) ((@nil Z)))))))))) ”
  &&  “ ((((@Zlength Z) (flat_data)) + (((@Zlength Z) (active)) - 0 ) ) <= ((line + 1 ) * ((@Zlength Z) (last_numbers)) )) ”
  &&  “ (((line + 1 ) * ((@Zlength Z) (last_numbers)) ) <= (((@Zlength Z) (last_numbers)) * ((@Zlength Z) (last_numbers)) )) ”
  &&  “ (LengthsPrefix items_2 (line + 1 ) ((@app Z) (lengths_data) (((@cons Z) (((@Zlength Z) (active))) ((@nil Z))))) ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (active)))) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k ((@Znth (@list Z)) (line) (items_2) ((@nil Z))) 0))))) ”
  &&  emp
).

Definition solver_entail_wit_7 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_before: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (i: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (i < depth)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 <= line)) (PreH10 : (line < n)) (PreH11 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH12 : (1 <= depth)) (PreH13 : (depth <= (line + 1 ))) (PreH14 : ((line + 1 ) <= n)) (PreH15 : (depth = ((@Zlength Z) (active)))) (PreH16 : (BoundedItem n active )) (PreH17 : (0 <= i)) (PreH18 : (i <= depth)) (PreH19 : (FlatPrefix items line flat_before )) (PreH20 : (flat_data = ((@app Z) (flat_before) (((@sublist Z) (0) (i) (active)))))) (PreH21 : (total = ((@Zlength Z) (flat_data)))) (PreH22 : (0 <= total)) (PreH23 : ((total + (depth - i ) ) <= ((line + 1 ) * n ))) (PreH24 : (((line + 1 ) * n ) <= (n * n ))) (PreH25 : (LengthsPrefix items (line + 1 ) lengths_data )) (PreH26 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 (line + 1 ) lengths_data )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
|--
  EX (items_2: (@list (@list Z)))  (cells_2: (@list (@option Z)))  (active_2: (@list Z))  (flat_before_2: (@list Z))  (flat_data_2: (@list Z))  (lengths_data_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = n) ”
  &&  “ (0 <= line) ”
  &&  “ (line < n) ”
  &&  “ (active_2 = ((@Znth (@list Z)) (line) (items_2) ((@nil Z)))) ”
  &&  “ (1 <= depth) ”
  &&  “ (depth <= (line + 1 )) ”
  &&  “ ((line + 1 ) <= n) ”
  &&  “ (depth = ((@Zlength Z) (active_2))) ”
  &&  “ (BoundedItem n active_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < depth) ”
  &&  “ (FlatPrefix items_2 line flat_before_2 ) ”
  &&  “ (flat_data_2 = ((@app Z) (flat_before_2) (((@sublist Z) (0) (i) (active_2))))) ”
  &&  “ (total = ((@Zlength Z) (flat_data_2))) ”
  &&  “ (0 <= total) ”
  &&  “ ((total + (depth - i ) ) <= ((line + 1 ) * n )) ”
  &&  “ (((line + 1 ) * n ) <= (n * n )) ”
  &&  “ (LengthsPrefix items_2 (line + 1 ) lengths_data_2 ) ”
  &&  “ (((@Zlength (@option Z)) (cells_2)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells_2 inhabitant) = ((@Some Z) ((Znth k active_2 0))))) ”
  &&  “ ((Znth i cells_2 inhabitant) = ((@Some Z) ((Znth i active_2 0)))) ”
  &&  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i active_2 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) i 0 1005 cells_2 )
  **  (IntArray.seg flat 0 total flat_data_2 )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 (line + 1 ) lengths_data_2 )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
.

Definition solver_entail_wit_8 :=
(
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_before: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (i: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Z) (last_numbers)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH5 : (Pre last_numbers )) (PreH6 : (Spec last_numbers items )) (PreH7 : (((@Zlength (@list Z)) (items)) = n)) (PreH8 : (0 <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1 ))) (PreH13 : ((line + 1 ) <= n)) (PreH14 : (depth = ((@Zlength Z) (active)))) (PreH15 : (BoundedItem n active )) (PreH16 : (0 <= i)) (PreH17 : (i < depth)) (PreH18 : (FlatPrefix items line flat_before )) (PreH19 : (flat_data = ((@app Z) (flat_before) (((@sublist Z) (0) (i) (active)))))) (PreH20 : (total = ((@Zlength Z) (flat_data)))) (PreH21 : (0 <= total)) (PreH22 : ((total + (depth - i ) ) <= ((line + 1 ) * n ))) (PreH23 : (((line + 1 ) * n ) <= (n * n ))) (PreH24 : (LengthsPrefix items (line + 1 ) lengths_data )) (PreH25 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH27 : ((Znth i cells inhabitant) = ((@Some Z) ((Znth i active 0))))),
  (IntArray.seg flat 0 (total + 1 ) ((@app Z) (flat_data) (((@cons Z) ((Znth i active 0)) ((@nil Z))))) )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.undef_seg flat (total + 1 ) (n * n ) )
  **  (IntArray.full values n last_numbers )
  **  (IntArray.seg lengths 0 (line + 1 ) lengths_data )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
|--
  EX (items_2: (@list (@list Z)))  (cells_2: (@list (@option Z)))  (active_2: (@list Z))  (flat_before_2: (@list Z))  (flat_data_2: (@list Z))  (lengths_data_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = n) ”
  &&  “ (0 <= line) ”
  &&  “ (line < n) ”
  &&  “ (active_2 = ((@Znth (@list Z)) (line) (items_2) ((@nil Z)))) ”
  &&  “ (1 <= depth) ”
  &&  “ (depth <= (line + 1 )) ”
  &&  “ ((line + 1 ) <= n) ”
  &&  “ (depth = ((@Zlength Z) (active_2))) ”
  &&  “ (BoundedItem n active_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= depth) ”
  &&  “ (FlatPrefix items_2 line flat_before_2 ) ”
  &&  “ (flat_data_2 = ((@app Z) (flat_before_2) (((@sublist Z) (0) ((i + 1 )) (active_2))))) ”
  &&  “ ((total + 1 ) = ((@Zlength Z) (flat_data_2))) ”
  &&  “ (0 <= (total + 1 )) ”
  &&  “ (((total + 1 ) + (depth - (i + 1 ) ) ) <= ((line + 1 ) * n )) ”
  &&  “ (((line + 1 ) * n ) <= (n * n )) ”
  &&  “ (LengthsPrefix items_2 (line + 1 ) lengths_data_2 ) ”
  &&  “ (((@Zlength (@option Z)) (cells_2)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells_2 inhabitant) = ((@Some Z) ((Znth k active_2 0))))) ”
  &&  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells_2 )
  **  (IntArray.seg flat 0 (total + 1 ) flat_data_2 )
  **  (IntArray.undef_seg flat (total + 1 ) (n * n ) )
  **  (IntArray.seg lengths 0 (line + 1 ) lengths_data_2 )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
) \/
(
forall (last_numbers: (@list Z)) (n: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_before: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (i: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Z) (last_numbers)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH5 : (Pre last_numbers )) (PreH6 : (Spec last_numbers items )) (PreH7 : (((@Zlength (@list Z)) (items)) = n)) (PreH8 : (0 <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1 ))) (PreH13 : ((line + 1 ) <= n)) (PreH14 : (depth = ((@Zlength Z) (active)))) (PreH15 : (BoundedItem n active )) (PreH16 : (0 <= i)) (PreH17 : (i < depth)) (PreH18 : (FlatPrefix items line flat_before )) (PreH19 : (flat_data = ((@app Z) (flat_before) (((@sublist Z) (0) (i) (active)))))) (PreH20 : (total = ((@Zlength Z) (flat_data)))) (PreH21 : (0 <= total)) (PreH22 : ((total + (depth - i ) ) <= ((line + 1 ) * n ))) (PreH23 : (((line + 1 ) * n ) <= (n * n ))) (PreH24 : (LengthsPrefix items (line + 1 ) lengths_data )) (PreH25 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH27 : ((Znth i cells inhabitant) = ((@Some Z) ((Znth i active 0))))),
  TT && emp 
|--
  EX (items_2: (@list (@list Z)))  (flat_before_2: (@list Z)) ,
  “ (((@app Z) (((@app Z) (flat_before) (((@sublist Z) (0) (i) (active))))) (((@cons Z) ((Znth i ((@Znth (@list Z)) (line) (items) ((@nil Z))) 0)) ((@nil Z))))) = ((@app Z) (flat_before_2) (((@sublist Z) (0) ((i + 1 )) (((@Znth (@list Z)) (line) (items_2) ((@nil Z)))))))) ”
  &&  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = ((@Zlength Z) (last_numbers))) ”
  &&  “ (((@Zlength Z) (active)) = ((@Zlength Z) (((@Znth (@list Z)) (line) (items_2) ((@nil Z)))))) ”
  &&  “ (BoundedItem ((@Zlength Z) (last_numbers)) ((@Znth (@list Z)) (line) (items_2) ((@nil Z))) ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (active))) ”
  &&  “ (FlatPrefix items_2 line flat_before_2 ) ”
  &&  “ ((((@Zlength Z) (flat_data)) + 1 ) = ((@Zlength Z) (((@app Z) (flat_before_2) (((@sublist Z) (0) ((i + 1 )) (((@Znth (@list Z)) (line) (items_2) ((@nil Z)))))))))) ”
  &&  “ (0 <= (((@Zlength Z) (flat_data)) + 1 )) ”
  &&  “ (((((@Zlength Z) (flat_data)) + 1 ) + (((@Zlength Z) (active)) - (i + 1 ) ) ) <= ((line + 1 ) * ((@Zlength Z) (last_numbers)) )) ”
  &&  “ (LengthsPrefix items_2 (line + 1 ) lengths_data ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (active)))) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k ((@Znth (@list Z)) (line) (items_2) ((@nil Z))) 0))))) ”
  &&  emp
).

Definition solver_entail_wit_9 :=
(
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_before: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (i: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (i >= depth)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 <= line)) (PreH10 : (line < n)) (PreH11 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH12 : (1 <= depth)) (PreH13 : (depth <= (line + 1 ))) (PreH14 : ((line + 1 ) <= n)) (PreH15 : (depth = ((@Zlength Z) (active)))) (PreH16 : (BoundedItem n active )) (PreH17 : (0 <= i)) (PreH18 : (i <= depth)) (PreH19 : (FlatPrefix items line flat_before )) (PreH20 : (flat_data = ((@app Z) (flat_before) (((@sublist Z) (0) (i) (active)))))) (PreH21 : (total = ((@Zlength Z) (flat_data)))) (PreH22 : (0 <= total)) (PreH23 : ((total + (depth - i ) ) <= ((line + 1 ) * n ))) (PreH24 : (((line + 1 ) * n ) <= (n * n ))) (PreH25 : (LengthsPrefix items (line + 1 ) lengths_data )) (PreH26 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 (line + 1 ) lengths_data )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
|--
  EX (items_2: (@list (@list Z)))  (cells_2: (@list (@option Z)))  (active_2: (@list Z))  (flat_data_2: (@list Z))  (lengths_data_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = n) ”
  &&  “ (0 <= (line + 1 )) ”
  &&  “ ((line + 1 ) <= n) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= (line + 1 )) ”
  &&  “ (depth = ((@Zlength Z) (active_2))) ”
  &&  “ (CurrentItem items_2 (line + 1 ) active_2 ) ”
  &&  “ (BoundedItem n active_2 ) ”
  &&  “ (total = ((@Zlength Z) (flat_data_2))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= ((line + 1 ) * n )) ”
  &&  “ (FlatPrefix items_2 (line + 1 ) flat_data_2 ) ”
  &&  “ (LengthsPrefix items_2 (line + 1 ) lengths_data_2 ) ”
  &&  “ (((@Zlength (@option Z)) (cells_2)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells_2 inhabitant) = ((@Some Z) ((Znth k active_2 0))))) ”
  &&  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells_2 )
  **  (IntArray.seg flat 0 total flat_data_2 )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 (line + 1 ) lengths_data_2 )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
) \/
(
forall (last_numbers: (@list Z)) (n: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_before: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (i: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (i >= depth)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 <= line)) (PreH10 : (line < n)) (PreH11 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH12 : (1 <= depth)) (PreH13 : (depth <= (line + 1 ))) (PreH14 : ((line + 1 ) <= n)) (PreH15 : (depth = ((@Zlength Z) (active)))) (PreH16 : (BoundedItem n active )) (PreH17 : (0 <= i)) (PreH18 : (i <= depth)) (PreH19 : (FlatPrefix items line flat_before )) (PreH20 : (flat_data = ((@app Z) (flat_before) (((@sublist Z) (0) (i) (active)))))) (PreH21 : (total = ((@Zlength Z) (flat_data)))) (PreH22 : (0 <= total)) (PreH23 : ((total + (depth - i ) ) <= ((line + 1 ) * n ))) (PreH24 : (((line + 1 ) * n ) <= (n * n ))) (PreH25 : (LengthsPrefix items (line + 1 ) lengths_data )) (PreH26 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  TT && emp 
|--
  EX (items_2: (@list (@list Z))) ,
  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = ((@Zlength Z) (last_numbers))) ”
  &&  “ (0 <= (line + 1 )) ”
  &&  “ (0 <= ((@Zlength Z) (active))) ”
  &&  “ (CurrentItem items_2 (line + 1 ) active ) ”
  &&  “ (BoundedItem ((@Zlength Z) (last_numbers)) active ) ”
  &&  “ (((@Zlength Z) (flat_data)) <= ((line + 1 ) * ((@Zlength Z) (last_numbers)) )) ”
  &&  “ (FlatPrefix items_2 (line + 1 ) ((@app Z) (flat_before) (((@sublist Z) (0) (i) (active)))) ) ”
  &&  “ (LengthsPrefix items_2 (line + 1 ) lengths_data ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (active)))) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0))))) ”
  &&  emp
).

Definition solver_entail_wit_10 :=
(
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) `(Inhabited (@list Z)) (PreH1 : (line >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 <= line)) (PreH10 : (line <= n)) (PreH11 : (0 <= depth)) (PreH12 : (depth <= line)) (PreH13 : (depth = ((@Zlength Z) (active)))) (PreH14 : (CurrentItem items line active )) (PreH15 : (BoundedItem n active )) (PreH16 : (total = ((@Zlength Z) (flat_data)))) (PreH17 : (0 <= total)) (PreH18 : (total <= (line * n ))) (PreH19 : (FlatPrefix items line flat_data )) (PreH20 : (LengthsPrefix items line lengths_data )) (PreH21 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  ((( &( "depth" ) )) # Int  |-> depth)
  **  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  EX (items_2: (@list (@list Z)))  (flat_data_2: (@list Z))  (lengths_data_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = n) ”
  &&  “ (flat_data_2 = (concat (items_2))) ”
  &&  “ (total = ((@Zlength Z) (flat_data_2))) ”
  &&  “ (((@Zlength Z) (lengths_data_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k lengths_data_2 0) = ((@Zlength Z) ((Znth k items_2 inhabitant))))) ”
  &&  ((( &( "depth" ) )) # Int  |->_)
  **  (IntArray.full values n last_numbers )
  **  (IntArray.undef_full ( &( "stack" ) ) 1005 )
  **  (IntArray.full flat total flat_data_2 )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.full lengths n lengths_data_2 )
) \/
(
forall (last_numbers: (@list Z)) (n: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) `(Inhabited (@list Z)) (PreH1 : (line >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 <= line)) (PreH10 : (line <= n)) (PreH11 : (0 <= depth)) (PreH12 : (depth <= line)) (PreH13 : (depth = ((@Zlength Z) (active)))) (PreH14 : (CurrentItem items line active )) (PreH15 : (BoundedItem n active )) (PreH16 : (total = ((@Zlength Z) (flat_data)))) (PreH17 : (0 <= total)) (PreH18 : (total <= (line * n ))) (PreH19 : (FlatPrefix items line flat_data )) (PreH20 : (LengthsPrefix items line lengths_data )) (PreH21 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  TT && emp 
|--
  EX (items_2: (@list (@list Z))) ,
  “ (flat_data = (concat (items_2))) ”
  &&  “ (Spec last_numbers items_2 ) ”
  &&  “ (((@Zlength (@list Z)) (items_2)) = ((@Zlength Z) (last_numbers))) ”
  &&  “ (((@Zlength Z) (flat_data)) = ((@Zlength Z) ((concat (items_2))))) ”
  &&  “ (((@Zlength Z) (lengths_data)) = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (last_numbers)))) -> ((Znth k lengths_data 0) = ((@Zlength Z) ((Znth k items_2 inhabitant))))) ”
  &&  emp
).

Definition solver_return_wit_1 :=
(
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (flat_data: (@list Z)) (lengths_data: (@list Z)) (total: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Z) (last_numbers)))) (PreH4 : (Spec last_numbers items )) (PreH5 : (((@Zlength (@list Z)) (items)) = n)) (PreH6 : (flat_data = (concat (items)))) (PreH7 : (total = ((@Zlength Z) (flat_data)))) (PreH8 : (((@Zlength Z) (lengths_data)) = n)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k lengths_data 0) = ((@Zlength Z) ((Znth k items inhabitant)))))),
  (IntArray.full values n last_numbers )
  **  (IntArray.full flat total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.full lengths n lengths_data )
|--
  EX (result: (@list (@list Z)))  (lengths_data_2: (@list Z)) ,
  “ (Spec last_numbers result ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((Znth i lengths_data_2 0) = ((@Zlength Z) ((Znth i result inhabitant))))) ”
  &&  “ (total = ((@Zlength Z) ((concat (result))))) ”
  &&  (IntArray.full values n last_numbers )
  **  (IntArray.full flat ((@Zlength Z) ((concat (result)))) (concat (result)) )
  **  (IntArray.undef_seg flat ((@Zlength Z) ((concat (result)))) (n * n ) )
  **  (IntArray.full lengths n lengths_data_2 )
) \/
(
forall (last_numbers: (@list Z)) (n: Z) (flat: Z) (items: (@list (@list Z))) (flat_data: (@list Z)) (lengths_data: (@list Z)) (total: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Z) (last_numbers)))) (PreH4 : (Spec last_numbers items )) (PreH5 : (((@Zlength (@list Z)) (items)) = n)) (PreH6 : (flat_data = (concat (items)))) (PreH7 : (total = ((@Zlength Z) (flat_data)))) (PreH8 : (((@Zlength Z) (lengths_data)) = n)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k lengths_data 0) = ((@Zlength Z) ((Znth k items inhabitant)))))),
  (IntArray.full flat total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
|--
  EX (result: (@list (@list Z))) ,
  “ (Spec last_numbers result ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((Znth i lengths_data 0) = ((@Zlength Z) ((Znth i result inhabitant))))) ”
  &&  “ (total = ((@Zlength Z) ((concat (result))))) ”
  &&  (IntArray.full flat ((@Zlength Z) ((concat (result)))) (concat (result)) )
  **  (IntArray.undef_seg flat ((@Zlength Z) ((concat (result)))) (n * n ) )
).

Definition solver_partial_solve_wit_1 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (line < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Z) (last_numbers)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH6 : (Pre last_numbers )) (PreH7 : (Spec last_numbers items )) (PreH8 : (((@Zlength (@list Z)) (items)) = n)) (PreH9 : (0 <= line)) (PreH10 : (line <= n)) (PreH11 : (0 <= depth)) (PreH12 : (depth <= line)) (PreH13 : (depth = ((@Zlength Z) (active)))) (PreH14 : (CurrentItem items line active )) (PreH15 : (BoundedItem n active )) (PreH16 : (total = ((@Zlength Z) (flat_data)))) (PreH17 : (0 <= total)) (PreH18 : (total <= (line * n ))) (PreH19 : (FlatPrefix items line flat_data )) (PreH20 : (LengthsPrefix items line lengths_data )) (PreH21 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ (line < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items ) ”
  &&  “ (((@Zlength (@list Z)) (items)) = n) ”
  &&  “ (0 <= line) ”
  &&  “ (line <= n) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= line) ”
  &&  “ (depth = ((@Zlength Z) (active))) ”
  &&  “ (CurrentItem items line active ) ”
  &&  “ (BoundedItem n active ) ”
  &&  “ (total = ((@Zlength Z) (flat_data))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (line * n )) ”
  &&  “ (FlatPrefix items line flat_data ) ”
  &&  “ (LengthsPrefix items line lengths_data ) ”
  &&  “ (((@Zlength (@option Z)) (cells)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0))))) ”
  &&  (((values + (line * sizeof(INT)))) # Int  |-> (Znth line last_numbers 0))
  **  (IntArray.missing_i values line 0 n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
.

Definition solver_partial_solve_wit_2 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : ((Znth line last_numbers 0) = 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Z) (last_numbers)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH7 : (Pre last_numbers )) (PreH8 : (Spec last_numbers items )) (PreH9 : (((@Zlength (@list Z)) (items)) = n)) (PreH10 : (0 <= line)) (PreH11 : (line <= n)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Z) (active)))) (PreH15 : (CurrentItem items line active )) (PreH16 : (BoundedItem n active )) (PreH17 : (total = ((@Zlength Z) (flat_data)))) (PreH18 : (0 <= total)) (PreH19 : (total <= (line * n ))) (PreH20 : (FlatPrefix items line flat_data )) (PreH21 : (LengthsPrefix items line lengths_data )) (PreH22 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ ((Znth line last_numbers 0) = 1) ”
  &&  “ (line < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items ) ”
  &&  “ (((@Zlength (@list Z)) (items)) = n) ”
  &&  “ (0 <= line) ”
  &&  “ (line <= n) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= line) ”
  &&  “ (depth = ((@Zlength Z) (active))) ”
  &&  “ (CurrentItem items line active ) ”
  &&  “ (BoundedItem n active ) ”
  &&  “ (total = ((@Zlength Z) (flat_data))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (line * n )) ”
  &&  “ (FlatPrefix items line flat_data ) ”
  &&  “ (LengthsPrefix items line lengths_data ) ”
  &&  “ (((@Zlength (@option Z)) (cells)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0))))) ”
  &&  (((( &( "stack" ) ) + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) depth 0 1005 cells )
  **  (IntArray.full values n last_numbers )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
.

Definition solver_partial_solve_wit_3 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Z) (last_numbers)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH5 : (Pre last_numbers )) (PreH6 : (Spec last_numbers items )) (PreH7 : (((@Zlength (@list Z)) (items)) = n)) (PreH8 : (0 <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1 ))) (PreH13 : (depth = ((@Zlength Z) (active)))) (PreH14 : (BoundedItem n active )) (PreH15 : (total = ((@Zlength Z) (flat_data)))) (PreH16 : (0 <= total)) (PreH17 : (total <= (line * n ))) (PreH18 : (FlatPrefix items line flat_data )) (PreH19 : (LengthsPrefix items line lengths_data )) (PreH20 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))),
  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
  **  (IntArray.undef_seg lengths line n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items ) ”
  &&  “ (((@Zlength (@list Z)) (items)) = n) ”
  &&  “ (0 <= line) ”
  &&  “ (line < n) ”
  &&  “ (active = ((@Znth (@list Z)) (line) (items) ((@nil Z)))) ”
  &&  “ (1 <= depth) ”
  &&  “ (depth <= (line + 1 )) ”
  &&  “ (depth = ((@Zlength Z) (active))) ”
  &&  “ (BoundedItem n active ) ”
  &&  “ (total = ((@Zlength Z) (flat_data))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (line * n )) ”
  &&  “ (FlatPrefix items line flat_data ) ”
  &&  “ (LengthsPrefix items line lengths_data ) ”
  &&  “ (((@Zlength (@option Z)) (cells)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0))))) ”
  &&  (((lengths + (line * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg lengths (line + 1 ) n )
  **  (IntArray.full values n last_numbers )
  **  (IntArray.mixed_full ( &( "stack" ) ) 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 line lengths_data )
.

Definition solver_partial_solve_wit_4 :=
forall (last_numbers: (@list Z)) (values: Z) (n: Z) (flat: Z) (lengths: Z) (items: (@list (@list Z))) (cells: (@list (@option Z))) (active: (@list Z)) (flat_before: (@list Z)) (flat_data: (@list Z)) (lengths_data: (@list Z)) (line: Z) (depth: Z) (i: Z) (total: Z)  `(Inhabited (@option Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Z) (last_numbers)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n)))) (PreH5 : (Pre last_numbers )) (PreH6 : (Spec last_numbers items )) (PreH7 : (((@Zlength (@list Z)) (items)) = n)) (PreH8 : (0 <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (@list Z)) (line) (items) ((@nil Z))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1 ))) (PreH13 : ((line + 1 ) <= n)) (PreH14 : (depth = ((@Zlength Z) (active)))) (PreH15 : (BoundedItem n active )) (PreH16 : (0 <= i)) (PreH17 : (i < depth)) (PreH18 : (FlatPrefix items line flat_before )) (PreH19 : (flat_data = ((@app Z) (flat_before) (((@sublist Z) (0) (i) (active)))))) (PreH20 : (total = ((@Zlength Z) (flat_data)))) (PreH21 : (0 <= total)) (PreH22 : ((total + (depth - i ) ) <= ((line + 1 ) * n ))) (PreH23 : (((line + 1 ) * n ) <= (n * n ))) (PreH24 : (LengthsPrefix items (line + 1 ) lengths_data )) (PreH25 : (((@Zlength (@option Z)) (cells)) = 1005)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0)))))) (PreH27 : ((Znth i cells inhabitant) = ((@Some Z) ((Znth i active 0))))),
  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) i 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.undef_seg flat total (n * n ) )
  **  (IntArray.seg lengths 0 (line + 1 ) lengths_data )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (last_numbers) (0))) /\ (((@Znth Z) (k) (last_numbers) (0)) <= n))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (Spec last_numbers items ) ”
  &&  “ (((@Zlength (@list Z)) (items)) = n) ”
  &&  “ (0 <= line) ”
  &&  “ (line < n) ”
  &&  “ (active = ((@Znth (@list Z)) (line) (items) ((@nil Z)))) ”
  &&  “ (1 <= depth) ”
  &&  “ (depth <= (line + 1 )) ”
  &&  “ ((line + 1 ) <= n) ”
  &&  “ (depth = ((@Zlength Z) (active))) ”
  &&  “ (BoundedItem n active ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < depth) ”
  &&  “ (FlatPrefix items line flat_before ) ”
  &&  “ (flat_data = ((@app Z) (flat_before) (((@sublist Z) (0) (i) (active))))) ”
  &&  “ (total = ((@Zlength Z) (flat_data))) ”
  &&  “ (0 <= total) ”
  &&  “ ((total + (depth - i ) ) <= ((line + 1 ) * n )) ”
  &&  “ (((line + 1 ) * n ) <= (n * n )) ”
  &&  “ (LengthsPrefix items (line + 1 ) lengths_data ) ”
  &&  “ (((@Zlength (@option Z)) (cells)) = 1005) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < depth)) -> ((Znth k cells inhabitant) = ((@Some Z) ((Znth k active 0))))) ”
  &&  “ ((Znth i cells inhabitant) = ((@Some Z) ((Znth i active 0)))) ”
  &&  (((flat + (total * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg flat (total + 1 ) (n * n ) )
  **  (IntArray.full values n last_numbers )
  **  (((( &( "stack" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i active 0))
  **  (IntArray.mixed_missing_i ( &( "stack" ) ) i 0 1005 cells )
  **  (IntArray.seg flat 0 total flat_data )
  **  (IntArray.seg lengths 0 (line + 1 ) lengths_data )
  **  (IntArray.undef_seg lengths (line + 1 ) n )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.

End VC_Correct.
