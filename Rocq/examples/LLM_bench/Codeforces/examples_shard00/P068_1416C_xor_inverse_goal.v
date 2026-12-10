From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i64;  * i32], void)%ctype :=
  fun F =>
ALL (input_values: (@list Z)),
ALL (a_before: Z),
ALL (tmp_before: Z),
HoareFun ([ * i32; i32;  * i64;  * i32], void)%ctype
  (fun '((_ as input), ((_ as n), ((_ as out_inv), (_ as out_x)))) =>
  (“ (1 <= ((@Zlength Z) (input_values))) ”
  &&  “ (((@Zlength Z) (input_values)) <= 300000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i input_values 0)) /\ ((Znth i input_values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (input_values))) ”
  &&  (IntArray.full input n input_values )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_before)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_before)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)))
  (fun '((_ as input), ((_ as n), ((_ as out_inv), (_ as out_x)))) (_ : unit) =>
  (EX (inv: Z)  (x: Z)  (cost_post: (@list (@list Z))) ,
  “ (Spec input_values ((@pair Z Z) (inv) (x)) ) ”
  &&  (IntArray.full input n input_values )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_post )
  **  ((( &( "a" ) )) # Ptr  |-> 0)
  **  ((( &( "tmp" ) )) # Ptr  |-> 0)
  **  ((out_inv) # Int64  |-> inv)
  **  ((out_x) # Int  |-> x)))
  F.
End solver.
Module free.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= cap) ”
  &&  (IntArray.undef_full ptr cap )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End free.
Module malloc.
Definition malloc_int : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (EX (cells: (@list (@option Z))) ,
  “ (retval <> 0) ”
  &&  “ (((@Zlength (@option Z)) (cells)) = cap) ”
  &&  (IntArray.mixed_full retval cap cells )))
  F.
End malloc.
Module solve.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (n_total: Z),
ALL (a_p: Z),
ALL (tmp_p: Z),
ALL (capacity: Z),
ALL (before: (@list Z)),
ALL (scratch: (@list (@option Z))),
ALL (cost_before: (@list (@list Z))),
HoareFun ([i32; i32; i32], void)%ctype
  (fun '((_ as l), ((_ as r), (_ as bit))) =>
  (“ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ ((-1) <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch)) = n_total) ”
  &&  “ (((@Zlength (@list Z)) (cost_before)) = 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (CostBound cost_before capacity ) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0)))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_before )))
  (fun '((_ as l), ((_ as r), (_ as bit))) (_ : unit) =>
  (EX (after: (@list Z))  (scratch_after: (@list (@option Z)))  (cost_after: (@list (@list Z))) ,
  “ (SolveEffect before after cost_before cost_after l r bit ) ”
  &&  “ (CostBound cost_after (capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i after 0)) /\ ((Znth i after 0) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total after )
  **  (IntArray.mixed_full tmp_p n_total scratch_after )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_after )))
  F.
End solve.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module free.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
End free.
Module malloc.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
End malloc.
Module solve.
Definition default : Assertion :=
  func_ptr_spec ( &( "solve" ) ) Specs.solve.default.
End solve.
End FnPtrSpec.

(*----- Function solve -----*)

Definition solve_safety_wit_1 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= l)) (PreH2 : (l <= r)) (PreH3 : (r <= n_total)) (PreH4 : (n_total <= 300000)) (PreH5 : ((-1) <= bit)) (PreH6 : (bit < 30)) (PreH7 : (((@Zlength Z) (before)) = n_total)) (PreH8 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH9 : (((@Zlength (@list Z)) (cost_before)) = 30)) (PreH10 : (0 <= capacity)) (PreH11 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH12 : (CostBound cost_before capacity )) (PreH13 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0))))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000)))),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_before )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_2 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z)  `(Inhabited (@list Z)) (PreH1 : (bit >= 0)) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : ((-1) <= bit)) (PreH7 : (bit < 30)) (PreH8 : (((@Zlength Z) (before)) = n_total)) (PreH9 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH10 : (((@Zlength (@list Z)) (cost_before)) = 30)) (PreH11 : (0 <= capacity)) (PreH12 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH13 : (CostBound cost_before capacity )) (PreH14 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0))))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000)))),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_before )
|--
  “ ((r - l ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r - l )) ”
.

Definition solve_safety_wit_3 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z)  `(Inhabited (@list Z)) (PreH1 : (bit >= 0)) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : ((-1) <= bit)) (PreH7 : (bit < 30)) (PreH8 : (((@Zlength Z) (before)) = n_total)) (PreH9 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH10 : (((@Zlength (@list Z)) (cost_before)) = 30)) (PreH11 : (0 <= capacity)) (PreH12 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH13 : (CostBound cost_before capacity )) (PreH14 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0))))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000)))),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_before )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_4 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z)  `(Inhabited (@list Z)) (PreH1 : ((r - l ) > 1)) (PreH2 : (bit >= 0)) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Z) (before)) = n_total)) (PreH10 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH11 : (((@Zlength (@list Z)) (cost_before)) = 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (CostBound cost_before capacity )) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0))))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000)))),
  ((( &( "ones" ) )) # Int64  |->_)
  **  ((( &( "zeros" ) )) # Int64  |-> 0)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_before )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_5 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z)  `(Inhabited (@list Z)) (PreH1 : ((r - l ) > 1)) (PreH2 : (bit >= 0)) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Z) (before)) = n_total)) (PreH10 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH11 : (((@Zlength (@list Z)) (cost_before)) = 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (CostBound cost_before capacity )) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0))))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000)))),
  ((( &( "zeros" ) )) # Int64  |->_)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_before )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_6 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ (0 <= (Znth i before 0)) ”
  &&  “ (bit <= 31) ”
  &&  “ (0 <= bit) ”
.

Definition solve_safety_wit_7 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_8 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_9 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ (((Znth 1 (Znth bit current_costs inhabitant) 0) + zeros ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth 1 (Znth bit current_costs inhabitant) 0) + zeros )) ”
) \/
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ (((Znth 1 (Znth bit current_costs inhabitant) 0) + zeros ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth 1 (Znth bit current_costs inhabitant) 0) + zeros )) ”
).

Definition solve_safety_wit_9_split_goal_1 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ (((Znth 1 (Znth bit current_costs inhabitant) 0) + zeros ) <= INT64_MAX) ”
.

Definition solve_safety_wit_9_split_goal_2 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ ((INT64_MIN) <= ((Znth 1 (Znth bit current_costs inhabitant) 0) + zeros )) ”
.

Definition solve_safety_wit_10 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> ((Znth 1 (Znth bit current_costs inhabitant) 0) + zeros ))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ ((ones + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (ones + 1 )) ”
.

Definition solve_safety_wit_11 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> ((Znth 1 (Znth bit current_costs inhabitant) 0) + zeros ))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_12 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_13 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ (((Znth 0 (Znth bit current_costs inhabitant) 0) + ones ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth 0 (Znth bit current_costs inhabitant) 0) + ones )) ”
) \/
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ (((Znth 0 (Znth bit current_costs inhabitant) 0) + ones ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth 0 (Znth bit current_costs inhabitant) 0) + ones )) ”
).

Definition solve_safety_wit_13_split_goal_1 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ (((Znth 0 (Znth bit current_costs inhabitant) 0) + ones ) <= INT64_MAX) ”
.

Definition solve_safety_wit_13_split_goal_2 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ ((INT64_MIN) <= ((Znth 0 (Znth bit current_costs inhabitant) 0) + ones )) ”
.

Definition solve_safety_wit_14 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> ((Znth 0 (Znth bit current_costs inhabitant) 0) + ones ))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ ((zeros + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (zeros + 1 )) ”
.

Definition solve_safety_wit_15 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> ((Znth 0 (Znth bit current_costs inhabitant) 0) + ones ))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_16 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> (ones + 1 ))
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> ((Znth 1 (Znth bit current_costs inhabitant) 0) + zeros ))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_17 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> (ones + 1 ))
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> ((Znth 1 (Znth bit current_costs inhabitant) 0) + zeros ))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_18 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> (zeros + 1 ))
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> ((Znth 0 (Znth bit current_costs inhabitant) 0) + ones ))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_19 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "zeros" ) )) # Int64  |-> (zeros + 1 ))
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> ((Znth 0 (Znth bit current_costs inhabitant) 0) + ones ))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_20 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : (0 <= bit)) (PreH10 : (bit < 30)) (PreH11 : (0 <= capacity)) (PreH12 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH13 : (((@Zlength Z) (before)) = n_total)) (PreH14 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH17 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (0 <= (Znth i before 0)) ”
  &&  “ (bit <= 31) ”
  &&  “ (0 <= bit) ”
.

Definition solve_safety_wit_21 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : (0 <= bit)) (PreH10 : (bit < 30)) (PreH11 : (0 <= capacity)) (PreH12 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH13 : (((@Zlength Z) (before)) = n_total)) (PreH14 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH17 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_22 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : (0 <= bit)) (PreH10 : (bit < 30)) (PreH11 : (0 <= capacity)) (PreH12 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH13 : (((@Zlength Z) (before)) = n_total)) (PreH14 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH17 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_23 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)) (PreH2 : (i < r)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (((@Zlength Z) (before)) = n_total)) (PreH15 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH18 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (IntArray.mixed_full tmp_p n_total ((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)) )
  **  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solve_safety_wit_24 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)) (PreH2 : (i < r)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (((@Zlength Z) (before)) = n_total)) (PreH15 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH18 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (IntArray.mixed_full tmp_p n_total ((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)) )
  **  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_25 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)) (PreH2 : (i < r)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (((@Zlength Z) (before)) = n_total)) (PreH15 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH18 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (IntArray.mixed_full tmp_p n_total ((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)) )
  **  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "p" ) )) # Int  |-> (p + 1 ))
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_26 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)) (PreH2 : (i < r)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (((@Zlength Z) (before)) = n_total)) (PreH15 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH18 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (IntArray.mixed_full tmp_p n_total ((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)) )
  **  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "p" ) )) # Int  |-> (p + 1 ))
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_27 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)) (PreH2 : (i < r)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (((@Zlength Z) (before)) = n_total)) (PreH15 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH18 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_28 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)) (PreH2 : (i < r)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (((@Zlength Z) (before)) = n_total)) (PreH15 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH18 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_29 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros ))) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : (((@Zlength Z) (before)) = n_total)) (PreH16 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH19 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1 )),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (0 <= (Znth i before 0)) ”
  &&  “ (bit <= 31) ”
  &&  “ (0 <= bit) ”
.

Definition solve_safety_wit_30 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros ))) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : (((@Zlength Z) (before)) = n_total)) (PreH16 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH19 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1 )),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_31 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (p < r)) (PreH2 : (ones <= INT64_MAX)) (PreH3 : (zeros <= INT64_MAX)) (PreH4 : (ones >= INT64_MIN)) (PreH5 : (zeros >= INT64_MIN)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : (0 <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros ))) (PreH24 : (0 <= bit)) (PreH25 : (bit < 30)) (PreH26 : (0 <= capacity)) (PreH27 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH28 : (((@Zlength Z) (before)) = n_total)) (PreH29 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH32 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH34 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.mixed_full tmp_p n_total ((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)) )
  **  (IntArray.full a_p n_total before )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solve_safety_wit_32 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (p < r)) (PreH2 : (ones <= INT64_MAX)) (PreH3 : (zeros <= INT64_MAX)) (PreH4 : (ones >= INT64_MIN)) (PreH5 : (zeros >= INT64_MIN)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : (0 <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros ))) (PreH24 : (0 <= bit)) (PreH25 : (bit < 30)) (PreH26 : (0 <= capacity)) (PreH27 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH28 : (((@Zlength Z) (before)) = n_total)) (PreH29 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH32 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH34 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.mixed_full tmp_p n_total ((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)) )
  **  (IntArray.full a_p n_total before )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_33 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (p < r)) (PreH2 : (ones <= INT64_MAX)) (PreH3 : (zeros <= INT64_MAX)) (PreH4 : (ones >= INT64_MIN)) (PreH5 : (zeros >= INT64_MIN)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : (0 <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros ))) (PreH24 : (0 <= bit)) (PreH25 : (bit < 30)) (PreH26 : (0 <= capacity)) (PreH27 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH28 : (((@Zlength Z) (before)) = n_total)) (PreH29 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH32 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH34 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.mixed_full tmp_p n_total ((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)) )
  **  (IntArray.full a_p n_total before )
  **  ((( &( "p" ) )) # Int  |-> (p + 1 ))
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_34 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (p < r)) (PreH2 : (ones <= INT64_MAX)) (PreH3 : (zeros <= INT64_MAX)) (PreH4 : (ones >= INT64_MIN)) (PreH5 : (zeros >= INT64_MIN)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : (0 <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros ))) (PreH24 : (0 <= bit)) (PreH25 : (bit < 30)) (PreH26 : (0 <= capacity)) (PreH27 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH28 : (((@Zlength Z) (before)) = n_total)) (PreH29 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH32 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH34 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.mixed_full tmp_p n_total ((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)) )
  **  (IntArray.full a_p n_total before )
  **  ((( &( "p" ) )) # Int  |-> (p + 1 ))
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_35 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros ))) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : (((@Zlength Z) (before)) = n_total)) (PreH16 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH19 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_36 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros ))) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : (((@Zlength Z) (before)) = n_total)) (PreH16 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH19 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_37 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (value: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (0 <= l)) (PreH2 : (l <= i)) (PreH3 : (i < r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (l <= mid)) (PreH7 : (mid <= r)) (PreH8 : (mid = (l + zeros ))) (PreH9 : (p = r)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : ((-1) <= (bit - 1 ))) (PreH15 : ((bit - 1 ) < 30)) (PreH16 : (((@Zlength Z) (before)) = n_total)) (PreH17 : (((@Zlength Z) (current)) = n_total)) (PreH18 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH19 : (mid <= ((@Zlength Z) (current)))) (PreH20 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH21 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH22 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH23 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH27 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH28 : ((Znth i scratch_current inhabitant) = ((@Some Z) (value)))) (PreH29 : (value = (Znth (i - l ) partitioned 0))) (PreH30 : (0 <= value)) (PreH31 : (value <= 1000000000)) (PreH32 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH33 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH34 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH35 : (PartitionCopyBack before current partitioned l r i )),
  (IntArray.full a_p ((@Zlength Z) (current)) ((@replace_Znth Z) (i) (value) (current)) )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_38 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (value: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (0 <= l)) (PreH2 : (l <= i)) (PreH3 : (i < r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (l <= mid)) (PreH7 : (mid <= r)) (PreH8 : (mid = (l + zeros ))) (PreH9 : (p = r)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : ((-1) <= (bit - 1 ))) (PreH15 : ((bit - 1 ) < 30)) (PreH16 : (((@Zlength Z) (before)) = n_total)) (PreH17 : (((@Zlength Z) (current)) = n_total)) (PreH18 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH19 : (mid <= ((@Zlength Z) (current)))) (PreH20 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH21 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH22 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH23 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH27 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH28 : ((Znth i scratch_current inhabitant) = ((@Some Z) (value)))) (PreH29 : (value = (Znth (i - l ) partitioned 0))) (PreH30 : (0 <= value)) (PreH31 : (value <= 1000000000)) (PreH32 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH33 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH34 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH35 : (PartitionCopyBack before current partitioned l r i )),
  (IntArray.full a_p ((@Zlength Z) (current)) ((@replace_Znth Z) (i) (value) (current)) )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_39 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (i >= r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= r)) (PreH9 : (mid = (l + zeros ))) (PreH10 : (p = r)) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : ((-1) <= (bit - 1 ))) (PreH16 : ((bit - 1 ) < 30)) (PreH17 : (((@Zlength Z) (before)) = n_total)) (PreH18 : (((@Zlength Z) (current)) = n_total)) (PreH19 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH20 : (mid <= ((@Zlength Z) (current)))) (PreH21 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH22 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH23 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH24 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH28 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH29 : ((i < r) -> ((((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0)))) /\ (0 <= (Znth (i - l ) partitioned 0))) /\ ((Znth (i - l ) partitioned 0) <= 1000000000)))) (PreH30 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH31 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH32 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH33 : (PartitionCopyBack before current partitioned l r i )),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current)) current )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ ((bit - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (bit - 1 )) ”
.

Definition solve_safety_wit_40 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (i >= r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= r)) (PreH9 : (mid = (l + zeros ))) (PreH10 : (p = r)) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : ((-1) <= (bit - 1 ))) (PreH16 : ((bit - 1 ) < 30)) (PreH17 : (((@Zlength Z) (before)) = n_total)) (PreH18 : (((@Zlength Z) (current)) = n_total)) (PreH19 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH20 : (mid <= ((@Zlength Z) (current)))) (PreH21 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH22 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH23 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH24 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH28 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH29 : ((i < r) -> ((((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0)))) /\ (0 <= (Znth (i - l ) partitioned 0))) /\ ((Znth (i - l ) partitioned 0) <= 1000000000)))) (PreH30 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH31 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH32 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH33 : (PartitionCopyBack before current partitioned l r i )),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current)) current )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_41 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (partition_before: (@list Z)) (partitioned: (@list Z)) (partition_scratch: (@list (@option Z))) (counted_costs: (@list (@list Z))) (first_after: (@list Z)) (first_scratch: (@list (@option Z))) (first_cost: (@list (@list Z))) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (0 <= l)) (PreH2 : (l <= mid)) (PreH3 : (mid <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (mid = (l + zeros ))) (PreH7 : (p = r)) (PreH8 : (0 <= bit)) (PreH9 : (bit < 30)) (PreH10 : (0 <= capacity)) (PreH11 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH12 : ((-1) <= (bit - 1 ))) (PreH13 : ((bit - 1 ) < 30)) (PreH14 : (((@Zlength Z) (partition_before)) = n_total)) (PreH15 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH16 : (((@Zlength (@option Z)) (partition_scratch)) = n_total)) (PreH17 : (((@Zlength Z) (first_after)) = n_total)) (PreH18 : (((@Zlength (@option Z)) (first_scratch)) = n_total)) (PreH19 : (((@Zlength (@list Z)) (first_cost)) = 30)) (PreH20 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b first_cost inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b first_cost inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b first_cost inhabitant) 0))))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k first_after 0)) /\ ((Znth k first_after 0) <= 1000000000)))) (PreH22 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k partition_scratch inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH23 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH24 : (StablePartitionPrefix before partition_scratch l r bit r p 1 )) (PreH25 : (PartitionCopyBack before partition_before partitioned l r r )) (PreH26 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1 ) )) (PreH27 : (CostBound first_cost ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) )),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (first_after)) first_after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (first_after)) first_scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 first_cost )
|--
  “ ((bit - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (bit - 1 )) ”
.

Definition solve_safety_wit_42 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (partition_before: (@list Z)) (partitioned: (@list Z)) (partition_scratch: (@list (@option Z))) (counted_costs: (@list (@list Z))) (first_after: (@list Z)) (first_scratch: (@list (@option Z))) (first_cost: (@list (@list Z))) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (0 <= l)) (PreH2 : (l <= mid)) (PreH3 : (mid <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (mid = (l + zeros ))) (PreH7 : (p = r)) (PreH8 : (0 <= bit)) (PreH9 : (bit < 30)) (PreH10 : (0 <= capacity)) (PreH11 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH12 : ((-1) <= (bit - 1 ))) (PreH13 : ((bit - 1 ) < 30)) (PreH14 : (((@Zlength Z) (partition_before)) = n_total)) (PreH15 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH16 : (((@Zlength (@option Z)) (partition_scratch)) = n_total)) (PreH17 : (((@Zlength Z) (first_after)) = n_total)) (PreH18 : (((@Zlength (@option Z)) (first_scratch)) = n_total)) (PreH19 : (((@Zlength (@list Z)) (first_cost)) = 30)) (PreH20 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b first_cost inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b first_cost inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b first_cost inhabitant) 0))))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k first_after 0)) /\ ((Znth k first_after 0) <= 1000000000)))) (PreH22 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k partition_scratch inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH23 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH24 : (StablePartitionPrefix before partition_scratch l r bit r p 1 )) (PreH25 : (PartitionCopyBack before partition_before partitioned l r r )) (PreH26 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1 ) )) (PreH27 : (CostBound first_cost ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) )),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (first_after)) first_after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (first_after)) first_scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 first_cost )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_entail_wit_1 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z)  `(Inhabited (@list Z)) (PreH1 : ((r - l ) > 1)) (PreH2 : (bit >= 0)) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Z) (before)) = n_total)) (PreH10 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH11 : (((@Zlength (@list Z)) (cost_before)) = 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (CostBound cost_before capacity )) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0))))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_before )
|--
  EX (current_costs: (@list (@list Z))) ,
  “ (0 <= l) ”
  &&  “ (l <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ ((0 + 0 ) = (l - l )) ”
  &&  “ (0 <= n_total) ”
  &&  “ (0 <= n_total) ”
  &&  “ (SolveCountPrefix before cost_before current_costs l l bit 0 0 ) ”
  &&  “ (CostBound current_costs (capacity + ((l - l ) * (l - l ) ) ) ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
) \/
(
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z)  `(Inhabited (@list Z)) (PreH1 : ((r - l ) > 1)) (PreH2 : (bit >= 0)) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Z) (before)) = n_total)) (PreH10 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH11 : (((@Zlength (@list Z)) (cost_before)) = 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (CostBound cost_before capacity )) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0))))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000)))),
  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_before )
|--
  EX (current_costs: (@list (@list Z))) ,
  “ (0 <= l) ”
  &&  “ (l <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ ((0 + 0 ) = (l - l )) ”
  &&  “ (0 <= n_total) ”
  &&  “ (0 <= n_total) ”
  &&  “ (SolveCountPrefix before cost_before current_costs l l bit 0 0 ) ”
  &&  “ (CostBound current_costs (capacity + ((l - l ) * (l - l ) ) ) ) ”
  &&  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
).

Definition solve_entail_wit_2_1 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> ((Znth 1 (Znth bit current_costs inhabitant) 0) + zeros ))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  EX (current_costs_2: (@list (@list Z))) ,
  “ (0 <= l) ”
  &&  “ (l <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (0 <= zeros) ”
  &&  “ (0 <= (ones + 1 )) ”
  &&  “ ((zeros + (ones + 1 ) ) = ((i + 1 ) - l )) ”
  &&  “ (zeros <= n_total) ”
  &&  “ ((ones + 1 ) <= n_total) ”
  &&  “ (SolveCountPrefix before cost_before current_costs_2 l (i + 1 ) bit zeros (ones + 1 ) ) ”
  &&  “ (CostBound current_costs_2 (capacity + (((i + 1 ) - l ) * ((i + 1 ) - l ) ) ) ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs_2)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs_2 inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs_2 inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs_2)) )
) \/
(
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  TT && emp 
|--
  “ (CostBound current_costs (capacity + (((i + 1 ) - l ) * ((i + 1 ) - l ) ) ) ) ”
  &&  “ (SolveCountPrefix before cost_before current_costs l (i + 1 ) bit zeros (ones + 1 ) ) ”
  &&  “ (((Znth 1 (Znth bit current_costs inhabitant) 0) + zeros ) = (Znth 1 (Znth bit current_costs inhabitant) 0)) ”
  &&  emp
).

Definition solve_entail_wit_2_1_split_goal_1 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (CostBound current_costs (capacity + (((i + 1 ) - l ) * ((i + 1 ) - l ) ) ) )
.

Definition solve_entail_wit_2_1_split_goal_2 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (SolveCountPrefix before cost_before current_costs l (i + 1 ) bit zeros (ones + 1 ) )
.

Definition solve_entail_wit_2_1_split_goal_3 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (((Znth 1 (Znth bit current_costs inhabitant) 0) + zeros ) = (Znth 1 (Znth bit current_costs inhabitant) 0))
.

Definition solve_entail_wit_2_2 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> ((Znth 0 (Znth bit current_costs inhabitant) 0) + ones ))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  EX (current_costs_2: (@list (@list Z))) ,
  “ (0 <= l) ”
  &&  “ (l <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (0 <= (zeros + 1 )) ”
  &&  “ (0 <= ones) ”
  &&  “ (((zeros + 1 ) + ones ) = ((i + 1 ) - l )) ”
  &&  “ ((zeros + 1 ) <= n_total) ”
  &&  “ (ones <= n_total) ”
  &&  “ (SolveCountPrefix before cost_before current_costs_2 l (i + 1 ) bit (zeros + 1 ) ones ) ”
  &&  “ (CostBound current_costs_2 (capacity + (((i + 1 ) - l ) * ((i + 1 ) - l ) ) ) ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs_2)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs_2 inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs_2 inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs_2)) )
) \/
(
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  TT && emp 
|--
  “ (CostBound current_costs (capacity + (((i + 1 ) - l ) * ((i + 1 ) - l ) ) ) ) ”
  &&  “ (SolveCountPrefix before cost_before current_costs l (i + 1 ) bit (zeros + 1 ) ones ) ”
  &&  “ (((Znth 0 (Znth bit current_costs inhabitant) 0) + ones ) = (Znth 0 (Znth bit current_costs inhabitant) 0)) ”
  &&  emp
).

Definition solve_entail_wit_2_2_split_goal_1 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (CostBound current_costs (capacity + (((i + 1 ) - l ) * ((i + 1 ) - l ) ) ) )
.

Definition solve_entail_wit_2_2_split_goal_2 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (SolveCountPrefix before cost_before current_costs l (i + 1 ) bit (zeros + 1 ) ones )
.

Definition solve_entail_wit_2_2_split_goal_3 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (((Znth 0 (Znth bit current_costs inhabitant) 0) + ones ) = (Znth 0 (Znth bit current_costs inhabitant) 0))
.

Definition solve_entail_wit_3 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  EX (counted_costs: (@list (@list Z)))  (scratch_current: (@list (@option Z))) ,
  “ (0 <= l) ”
  &&  “ (l <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= l) ”
  &&  “ (l <= l) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current l r bit l l 0 ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
) \/
(
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth bit current_costs inhabitant) 0) <= INT64_MAX)) (PreH2 : ((Znth 0 (Znth bit current_costs inhabitant) 0) <= INT64_MAX)) (PreH3 : ((Znth 1 (Znth bit current_costs inhabitant) 0) >= INT64_MIN)) (PreH4 : ((Znth 0 (Znth bit current_costs inhabitant) 0) >= INT64_MIN)) (PreH5 : (i >= r)) (PreH6 : (0 <= l)) (PreH7 : (l <= i)) (PreH8 : (i <= r)) (PreH9 : (r <= n_total)) (PreH10 : (n_total <= 300000)) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : (((@Zlength Z) (before)) = n_total)) (PreH16 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH18 : (0 <= zeros)) (PreH19 : (0 <= ones)) (PreH20 : ((zeros + ones ) = (i - l ))) (PreH21 : (zeros <= n_total)) (PreH22 : (ones <= n_total)) (PreH23 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH24 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )),
  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  EX (counted_costs: (@list (@list Z))) ,
  “ (0 <= l) ”
  &&  “ (l <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= l) ”
  &&  “ (l <= l) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch l r bit l l 0 ) ”
  &&  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
).

Definition solve_entail_wit_4_1 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)) (PreH2 : (i < r)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (((@Zlength Z) (before)) = n_total)) (PreH15 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH18 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (IntArray.mixed_full tmp_p n_total ((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)) )
  **  (IntArray.full a_p n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  EX (counted_costs_2: (@list (@list Z)))  (scratch_current_2: (@list (@option Z))) ,
  “ (0 <= l) ”
  &&  “ (l <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs_2 (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current_2 l r bit (i + 1 ) (p + 1 ) 0 ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch_current_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2 )
) \/
(
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)) (PreH2 : (i < r)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (((@Zlength Z) (before)) = n_total)) (PreH15 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH18 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  TT && emp 
|--
  “ (StablePartitionPrefix before ((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)) l r bit (i + 1 ) (p + 1 ) 0 ) ”
  &&  “ (((@Zlength (@option Z)) (((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)))) = n_total) ”
  &&  emp
).

Definition solve_entail_wit_4_1_split_goal_1 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)) (PreH2 : (i < r)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (((@Zlength Z) (before)) = n_total)) (PreH15 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH18 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (StablePartitionPrefix before ((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)) l r bit (i + 1 ) (p + 1 ) 0 )
.

Definition solve_entail_wit_4_1_split_goal_2 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)) (PreH2 : (i < r)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (((@Zlength Z) (before)) = n_total)) (PreH15 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH18 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (((@Zlength (@option Z)) (((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)))) = n_total)
.

Definition solve_entail_wit_4_2 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)) (PreH2 : (i < r)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (((@Zlength Z) (before)) = n_total)) (PreH15 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH18 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (IntArray.full a_p n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  EX (counted_costs_2: (@list (@list Z)))  (scratch_current_2: (@list (@option Z))) ,
  “ (0 <= l) ”
  &&  “ (l <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= p) ”
  &&  “ (p <= (i + 1 )) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs_2 (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current_2 l r bit (i + 1 ) p 0 ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch_current_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2 )
) \/
(
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)) (PreH2 : (i < r)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (((@Zlength Z) (before)) = n_total)) (PreH15 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH18 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  TT && emp 
|--
  “ (StablePartitionPrefix before scratch_current l r bit (i + 1 ) p 0 ) ”
  &&  emp
).

Definition solve_entail_wit_4_2_split_goal_1 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)) (PreH2 : (i < r)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (((@Zlength Z) (before)) = n_total)) (PreH15 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH18 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (StablePartitionPrefix before scratch_current l r bit (i + 1 ) p 0 )
.

Definition solve_entail_wit_5 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : (i >= r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : (0 <= bit)) (PreH10 : (bit < 30)) (PreH11 : (0 <= capacity)) (PreH12 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH13 : (((@Zlength Z) (before)) = n_total)) (PreH14 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH17 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  EX (counted_costs_2: (@list (@list Z)))  (scratch_current_2: (@list (@option Z))) ,
  “ (0 <= l) ”
  &&  “ (l <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= p) ”
  &&  “ (p <= p) ”
  &&  “ (p <= r) ”
  &&  “ (p = (l + zeros )) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs_2 (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current_2 l r bit l p 1 ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch_current_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2 )
) \/
(
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : (i >= r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : (0 <= bit)) (PreH10 : (bit < 30)) (PreH11 : (0 <= capacity)) (PreH12 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH13 : (((@Zlength Z) (before)) = n_total)) (PreH14 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH17 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  TT && emp 
|--
  “ (StablePartitionPrefix before scratch_current l r bit l p 1 ) ”
  &&  “ (p = (l + zeros )) ”
  &&  emp
).

Definition solve_entail_wit_5_split_goal_1 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : (i >= r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : (0 <= bit)) (PreH10 : (bit < 30)) (PreH11 : (0 <= capacity)) (PreH12 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH13 : (((@Zlength Z) (before)) = n_total)) (PreH14 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH17 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (StablePartitionPrefix before scratch_current l r bit l p 1 )
.

Definition solve_entail_wit_5_split_goal_2 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : (i >= r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : (0 <= bit)) (PreH10 : (bit < 30)) (PreH11 : (0 <= capacity)) (PreH12 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH13 : (((@Zlength Z) (before)) = n_total)) (PreH14 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH17 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (p = (l + zeros ))
.

Definition solve_entail_wit_6 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros ))) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : (((@Zlength Z) (before)) = n_total)) (PreH16 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH19 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (p < r) ”
  &&  “ (ones <= INT64_MAX) ”
  &&  “ (zeros <= INT64_MAX) ”
  &&  “ (ones >= INT64_MIN) ”
  &&  “ (zeros >= INT64_MIN) ”
  &&  “ (mid <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (bit <= INT_MAX) ”
  &&  “ (l <= INT_MAX) ”
  &&  “ (mid >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (bit >= INT_MIN) ”
  &&  “ (l >= INT_MIN) ”
  &&  “ (i < r) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= p) ”
  &&  “ (p <= r) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current l r bit i p 1 ) ”
  &&  “ ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0) ”
  &&  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (IntArray.full a_p n_total before )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
) \/
(
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (ones <= INT64_MAX)) (PreH2 : (zeros <= INT64_MAX)) (PreH3 : (ones >= INT64_MIN)) (PreH4 : (zeros >= INT64_MIN)) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (r <= INT_MAX)) (PreH10 : (l <= INT_MAX)) (PreH11 : (p >= INT_MIN)) (PreH12 : (mid >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (bit >= INT_MIN)) (PreH15 : (r >= INT_MIN)) (PreH16 : (l >= INT_MIN)) (PreH17 : (i < r)) (PreH18 : (0 <= l)) (PreH19 : (l <= i)) (PreH20 : (i <= r)) (PreH21 : (r <= n_total)) (PreH22 : (n_total <= 300000)) (PreH23 : (l <= mid)) (PreH24 : (mid <= p)) (PreH25 : (p <= r)) (PreH26 : (mid = (l + zeros ))) (PreH27 : (0 <= bit)) (PreH28 : (bit < 30)) (PreH29 : (0 <= capacity)) (PreH30 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH31 : (((@Zlength Z) (before)) = n_total)) (PreH32 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH34 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH35 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH36 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH37 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  TT && emp 
|--
  “ (p < r) ”
  &&  emp
).

Definition solve_entail_wit_6_split_goal_1 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (ones <= INT64_MAX)) (PreH2 : (zeros <= INT64_MAX)) (PreH3 : (ones >= INT64_MIN)) (PreH4 : (zeros >= INT64_MIN)) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (r <= INT_MAX)) (PreH10 : (l <= INT_MAX)) (PreH11 : (p >= INT_MIN)) (PreH12 : (mid >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (bit >= INT_MIN)) (PreH15 : (r >= INT_MIN)) (PreH16 : (l >= INT_MIN)) (PreH17 : (i < r)) (PreH18 : (0 <= l)) (PreH19 : (l <= i)) (PreH20 : (i <= r)) (PreH21 : (r <= n_total)) (PreH22 : (n_total <= 300000)) (PreH23 : (l <= mid)) (PreH24 : (mid <= p)) (PreH25 : (p <= r)) (PreH26 : (mid = (l + zeros ))) (PreH27 : (0 <= bit)) (PreH28 : (bit < 30)) (PreH29 : (0 <= capacity)) (PreH30 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH31 : (((@Zlength Z) (before)) = n_total)) (PreH32 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH34 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH35 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH36 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH37 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (p < r)
.

Definition solve_entail_wit_7_1 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (p < r)) (PreH2 : (ones <= INT64_MAX)) (PreH3 : (zeros <= INT64_MAX)) (PreH4 : (ones >= INT64_MIN)) (PreH5 : (zeros >= INT64_MIN)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : (0 <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros ))) (PreH24 : (0 <= bit)) (PreH25 : (bit < 30)) (PreH26 : (0 <= capacity)) (PreH27 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH28 : (((@Zlength Z) (before)) = n_total)) (PreH29 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH32 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH34 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.mixed_full tmp_p n_total ((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)) )
  **  (IntArray.full a_p n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  EX (counted_costs_2: (@list (@list Z)))  (scratch_current_2: (@list (@option Z))) ,
  “ (0 <= l) ”
  &&  “ (l <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= r) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs_2 (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current_2 l r bit (i + 1 ) (p + 1 ) 1 ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch_current_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2 )
) \/
(
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (p < r)) (PreH2 : (ones <= INT64_MAX)) (PreH3 : (zeros <= INT64_MAX)) (PreH4 : (ones >= INT64_MIN)) (PreH5 : (zeros >= INT64_MIN)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : (0 <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros ))) (PreH24 : (0 <= bit)) (PreH25 : (bit < 30)) (PreH26 : (0 <= capacity)) (PreH27 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH28 : (((@Zlength Z) (before)) = n_total)) (PreH29 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH32 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH34 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  TT && emp 
|--
  “ (StablePartitionPrefix before ((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)) l r bit (i + 1 ) (p + 1 ) 1 ) ”
  &&  “ (((@Zlength (@option Z)) (((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)))) = n_total) ”
  &&  emp
).

Definition solve_entail_wit_7_1_split_goal_1 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (p < r)) (PreH2 : (ones <= INT64_MAX)) (PreH3 : (zeros <= INT64_MAX)) (PreH4 : (ones >= INT64_MIN)) (PreH5 : (zeros >= INT64_MIN)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : (0 <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros ))) (PreH24 : (0 <= bit)) (PreH25 : (bit < 30)) (PreH26 : (0 <= capacity)) (PreH27 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH28 : (((@Zlength Z) (before)) = n_total)) (PreH29 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH32 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH34 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (StablePartitionPrefix before ((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)) l r bit (i + 1 ) (p + 1 ) 1 )
.

Definition solve_entail_wit_7_1_split_goal_2 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (p < r)) (PreH2 : (ones <= INT64_MAX)) (PreH3 : (zeros <= INT64_MAX)) (PreH4 : (ones >= INT64_MIN)) (PreH5 : (zeros >= INT64_MIN)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : (0 <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros ))) (PreH24 : (0 <= bit)) (PreH25 : (bit < 30)) (PreH26 : (0 <= capacity)) (PreH27 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH28 : (((@Zlength Z) (before)) = n_total)) (PreH29 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH32 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH34 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (((@Zlength (@option Z)) (((@replace_Znth (@option Z)) (p) (((@Some Z) ((Znth i before 0)))) (scratch_current)))) = n_total)
.

Definition solve_entail_wit_7_2 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros ))) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : (((@Zlength Z) (before)) = n_total)) (PreH16 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH19 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  EX (counted_costs_2: (@list (@list Z)))  (scratch_current_2: (@list (@option Z))) ,
  “ (0 <= l) ”
  &&  “ (l <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= p) ”
  &&  “ (p <= r) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs_2 (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current_2 l r bit (i + 1 ) p 1 ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch_current_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2 )
) \/
(
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros ))) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : (((@Zlength Z) (before)) = n_total)) (PreH16 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH19 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  TT && emp 
|--
  “ (StablePartitionPrefix before scratch_current l r bit (i + 1 ) p 1 ) ”
  &&  emp
).

Definition solve_entail_wit_7_2_split_goal_1 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros ))) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : (((@Zlength Z) (before)) = n_total)) (PreH16 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH19 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH21 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)),
  (StablePartitionPrefix before scratch_current l r bit (i + 1 ) p 1 )
.

Definition solve_entail_wit_8 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (i >= r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros ))) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : (((@Zlength Z) (before)) = n_total)) (PreH16 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH19 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1 )),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  EX (counted_costs_2: (@list (@list Z)))  (scratch_current_2: (@list (@option Z)))  (current: (@list Z))  (partitioned: (@list Z)) ,
  “ (0 <= l) ”
  &&  “ (l <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= r) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (p = r) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) < 30) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength Z) (current)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = n_total) ”
  &&  “ (mid <= ((@Zlength Z) (current))) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = ((@Zlength Z) (current))) ”
  &&  “ (((@Zlength Z) (partitioned)) = (r - l )) ”
  &&  “ (((@Zlength (@list Z)) (counted_costs_2)) = 30) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs_2 inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs_2 inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs_2 inhabitant) 0)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current_2 inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0))))) ”
  &&  “ ((l < r) -> ((((Znth l scratch_current_2 inhabitant) = ((@Some Z) ((Znth (l - l ) partitioned 0)))) /\ (0 <= (Znth (l - l ) partitioned 0))) /\ ((Znth (l - l ) partitioned 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs_2 (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1 ) ”
  &&  “ (PartitionCopyBack before current partitioned l r l ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current)) current )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2 )
) \/
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (i >= r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros ))) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : (((@Zlength Z) (before)) = n_total)) (PreH16 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH19 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1 )),
  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  EX (counted_costs_2: (@list (@list Z)))  (scratch_current_2: (@list (@option Z)))  (current: (@list Z))  (partitioned: (@list Z)) ,
  “ (0 <= l) ”
  &&  “ (l <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= r) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (p = r) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) < 30) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength Z) (current)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = n_total) ”
  &&  “ (mid <= ((@Zlength Z) (current))) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = ((@Zlength Z) (current))) ”
  &&  “ (((@Zlength Z) (partitioned)) = (r - l )) ”
  &&  “ (((@Zlength (@list Z)) (counted_costs_2)) = 30) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs_2 inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs_2 inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs_2 inhabitant) 0)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current_2 inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0))))) ”
  &&  “ ((l < r) -> ((((Znth l scratch_current_2 inhabitant) = ((@Some Z) ((Znth (l - l ) partitioned 0)))) /\ (0 <= (Znth (l - l ) partitioned 0))) /\ ((Znth (l - l ) partitioned 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs_2 (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1 ) ”
  &&  “ (PartitionCopyBack before current partitioned l r l ) ”
  &&  (IntArray.full a_p ((@Zlength Z) (current)) current )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2 )
).

Definition solve_entail_wit_9 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (counted_costs: (@list (@list Z))) (i: Z) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= r)) (PreH9 : (mid = (l + zeros ))) (PreH10 : (p = r)) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : ((-1) <= (bit - 1 ))) (PreH16 : ((bit - 1 ) < 30)) (PreH17 : (((@Zlength Z) (before)) = n_total)) (PreH18 : (((@Zlength Z) (current)) = n_total)) (PreH19 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH20 : (mid <= ((@Zlength Z) (current)))) (PreH21 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH22 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH23 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH24 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH28 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH29 : ((i < r) -> ((((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0)))) /\ (0 <= (Znth (i - l ) partitioned 0))) /\ ((Znth (i - l ) partitioned 0) <= 1000000000)))) (PreH30 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH31 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH32 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH33 : (PartitionCopyBack before current partitioned l r i )),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current)) current )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  EX (counted_costs_2: (@list (@list Z)))  (scratch_current_2: (@list (@option Z)))  (current_2: (@list Z))  (partitioned_2: (@list Z)) ,
  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i < r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= r) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (p = r) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) < 30) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength Z) (current_2)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = n_total) ”
  &&  “ (mid <= ((@Zlength Z) (current_2))) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = ((@Zlength Z) (current_2))) ”
  &&  “ (((@Zlength Z) (partitioned_2)) = (r - l )) ”
  &&  “ (((@Zlength (@list Z)) (counted_costs_2)) = 30) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs_2 inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs_2 inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs_2 inhabitant) 0)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current_2 0)) /\ ((Znth k current_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current_2)))) -> ((0 <= (Znth k current_2 0)) /\ ((Znth k current_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned_2)))) -> ((0 <= (Znth k partitioned_2 0)) /\ ((Znth k partitioned_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current_2 inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned_2 0))))) ”
  &&  “ ((Znth i scratch_current_2 inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned_2 0)))) ”
  &&  “ (0 <= (Znth (i - l ) partitioned_2 0)) ”
  &&  “ ((Znth (i - l ) partitioned_2 0) <= 1000000000) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs_2 (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1 ) ”
  &&  “ (PartitionCopyBack before current_2 partitioned_2 l r i ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current_2)) current_2 )
  **  (((tmp_p + (i * sizeof(INT)))) # Int  |-> (Znth (i - l ) partitioned_2 0))
  **  (IntArray.mixed_missing_i tmp_p i 0 ((@Zlength Z) (current_2)) scratch_current_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2 )
) \/
(
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (counted_costs: (@list (@list Z))) (i: Z) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= r)) (PreH9 : (mid = (l + zeros ))) (PreH10 : (p = r)) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : ((-1) <= (bit - 1 ))) (PreH16 : ((bit - 1 ) < 30)) (PreH17 : (((@Zlength Z) (before)) = n_total)) (PreH18 : (((@Zlength Z) (current)) = n_total)) (PreH19 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH20 : (mid <= ((@Zlength Z) (current)))) (PreH21 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH22 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH23 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH24 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH28 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH29 : ((i < r) -> ((((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0)))) /\ (0 <= (Znth (i - l ) partitioned 0))) /\ ((Znth (i - l ) partitioned 0) <= 1000000000)))) (PreH30 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH31 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH32 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH33 : (PartitionCopyBack before current partitioned l r i )),
  TT && emp 
|--
  EX (partitioned_2: (@list Z)) ,
  “ ((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned_2 0)))) ”
  &&  “ (((@Zlength Z) (partitioned_2)) = (r - l )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned_2)))) -> ((0 <= (Znth k partitioned_2 0)) /\ ((Znth k partitioned_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned_2 0))))) ”
  &&  “ ((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned_2 0)))) ”
  &&  “ (0 <= (Znth (i - l ) partitioned_2 0)) ”
  &&  “ ((Znth (i - l ) partitioned_2 0) <= 1000000000) ”
  &&  “ (PartitionCopyBack before current partitioned_2 l r i ) ”
  &&  emp
).

Definition solve_entail_wit_10 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (0 <= l)) (PreH2 : (l <= i)) (PreH3 : (i < r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (l <= mid)) (PreH7 : (mid <= r)) (PreH8 : (mid = (l + zeros ))) (PreH9 : (p = r)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : ((-1) <= (bit - 1 ))) (PreH15 : ((bit - 1 ) < 30)) (PreH16 : (((@Zlength Z) (before)) = n_total)) (PreH17 : (((@Zlength Z) (current)) = n_total)) (PreH18 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH19 : (mid <= ((@Zlength Z) (current)))) (PreH20 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH21 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH22 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH23 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH27 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH28 : ((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0))))) (PreH29 : (0 <= (Znth (i - l ) partitioned 0))) (PreH30 : ((Znth (i - l ) partitioned 0) <= 1000000000)) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH32 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH33 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH34 : (PartitionCopyBack before current partitioned l r i )),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current)) current )
  **  (((tmp_p + (i * sizeof(INT)))) # Int  |-> (Znth (i - l ) partitioned 0))
  **  (IntArray.mixed_missing_i tmp_p i 0 ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  EX (counted_costs_2: (@list (@list Z)))  (scratch_current_2: (@list (@option Z)))  (current_2: (@list Z))  (partitioned_2: (@list Z)) ,
  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i < r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= r) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (p = r) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) < 30) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength Z) (current_2)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = n_total) ”
  &&  “ (mid <= ((@Zlength Z) (current_2))) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = ((@Zlength Z) (current_2))) ”
  &&  “ (((@Zlength Z) (partitioned_2)) = (r - l )) ”
  &&  “ (((@Zlength (@list Z)) (counted_costs_2)) = 30) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs_2 inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs_2 inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs_2 inhabitant) 0)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current_2 0)) /\ ((Znth k current_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current_2)))) -> ((0 <= (Znth k current_2 0)) /\ ((Znth k current_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned_2)))) -> ((0 <= (Znth k partitioned_2 0)) /\ ((Znth k partitioned_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current_2 inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned_2 0))))) ”
  &&  “ ((Znth i scratch_current_2 inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0)))) ”
  &&  “ ((Znth (i - l ) partitioned 0) = (Znth (i - l ) partitioned_2 0)) ”
  &&  “ (0 <= (Znth (i - l ) partitioned 0)) ”
  &&  “ ((Znth (i - l ) partitioned 0) <= 1000000000) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs_2 (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1 ) ”
  &&  “ (PartitionCopyBack before current_2 partitioned_2 l r i ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current_2)) current_2 )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current_2)) scratch_current_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2 )
) \/
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : ((Znth (i - l ) partitioned 0) <= INT_MAX)) (PreH2 : ((Znth (i - l ) partitioned 0) >= INT_MIN)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i < r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= mid)) (PreH9 : (mid <= r)) (PreH10 : (mid = (l + zeros ))) (PreH11 : (p = r)) (PreH12 : (0 <= bit)) (PreH13 : (bit < 30)) (PreH14 : (0 <= capacity)) (PreH15 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH16 : ((-1) <= (bit - 1 ))) (PreH17 : ((bit - 1 ) < 30)) (PreH18 : (((@Zlength Z) (before)) = n_total)) (PreH19 : (((@Zlength Z) (current)) = n_total)) (PreH20 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH21 : (mid <= ((@Zlength Z) (current)))) (PreH22 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH23 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH24 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH25 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH29 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH30 : ((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0))))) (PreH31 : (0 <= (Znth (i - l ) partitioned 0))) (PreH32 : ((Znth (i - l ) partitioned 0) <= 1000000000)) (PreH33 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH34 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH35 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH36 : (PartitionCopyBack before current partitioned l r i )),
  (IntArray.full a_p ((@Zlength Z) (current)) current )
  **  (((tmp_p + (i * sizeof(INT)))) # Int  |-> (Znth (i - l ) partitioned 0))
  **  (IntArray.mixed_missing_i tmp_p i 0 ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  EX (counted_costs_2: (@list (@list Z)))  (scratch_current_2: (@list (@option Z)))  (current_2: (@list Z))  (partitioned_2: (@list Z)) ,
  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i < r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= r) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (p = r) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) < 30) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength Z) (current_2)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = n_total) ”
  &&  “ (mid <= ((@Zlength Z) (current_2))) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = ((@Zlength Z) (current_2))) ”
  &&  “ (((@Zlength Z) (partitioned_2)) = (r - l )) ”
  &&  “ (((@Zlength (@list Z)) (counted_costs_2)) = 30) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs_2 inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs_2 inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs_2 inhabitant) 0)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current_2 0)) /\ ((Znth k current_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current_2)))) -> ((0 <= (Znth k current_2 0)) /\ ((Znth k current_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned_2)))) -> ((0 <= (Znth k partitioned_2 0)) /\ ((Znth k partitioned_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current_2 inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned_2 0))))) ”
  &&  “ ((Znth i scratch_current_2 inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0)))) ”
  &&  “ ((Znth (i - l ) partitioned 0) = (Znth (i - l ) partitioned_2 0)) ”
  &&  “ (0 <= (Znth (i - l ) partitioned 0)) ”
  &&  “ ((Znth (i - l ) partitioned 0) <= 1000000000) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs_2 (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1 ) ”
  &&  “ (PartitionCopyBack before current_2 partitioned_2 l r i ) ”
  &&  (IntArray.full a_p ((@Zlength Z) (current_2)) current_2 )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current_2)) scratch_current_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2 )
).

Definition solve_entail_wit_11 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (value: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (0 <= l)) (PreH2 : (l <= i)) (PreH3 : (i < r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (l <= mid)) (PreH7 : (mid <= r)) (PreH8 : (mid = (l + zeros ))) (PreH9 : (p = r)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : ((-1) <= (bit - 1 ))) (PreH15 : ((bit - 1 ) < 30)) (PreH16 : (((@Zlength Z) (before)) = n_total)) (PreH17 : (((@Zlength Z) (current)) = n_total)) (PreH18 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH19 : (mid <= ((@Zlength Z) (current)))) (PreH20 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH21 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH22 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH23 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH27 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH28 : ((Znth i scratch_current inhabitant) = ((@Some Z) (value)))) (PreH29 : (value = (Znth (i - l ) partitioned 0))) (PreH30 : (0 <= value)) (PreH31 : (value <= 1000000000)) (PreH32 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH33 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH34 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH35 : (PartitionCopyBack before current partitioned l r i )),
  (IntArray.full a_p ((@Zlength Z) (current)) ((@replace_Znth Z) (i) (value) (current)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  EX (counted_costs_2: (@list (@list Z)))  (scratch_current_2: (@list (@option Z)))  (current_2: (@list Z))  (partitioned_2: (@list Z)) ,
  “ (0 <= l) ”
  &&  “ (l <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= r) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (p = r) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) < 30) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength Z) (current_2)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = n_total) ”
  &&  “ (mid <= ((@Zlength Z) (current_2))) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = ((@Zlength Z) (current_2))) ”
  &&  “ (((@Zlength Z) (partitioned_2)) = (r - l )) ”
  &&  “ (((@Zlength (@list Z)) (counted_costs_2)) = 30) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs_2 inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs_2 inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs_2 inhabitant) 0)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current_2 0)) /\ ((Znth k current_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current_2)))) -> ((0 <= (Znth k current_2 0)) /\ ((Znth k current_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned_2)))) -> ((0 <= (Znth k partitioned_2 0)) /\ ((Znth k partitioned_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current_2 inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned_2 0))))) ”
  &&  “ (((i + 1 ) < r) -> ((((Znth (i + 1 ) scratch_current_2 inhabitant) = ((@Some Z) ((Znth ((i + 1 ) - l ) partitioned_2 0)))) /\ (0 <= (Znth ((i + 1 ) - l ) partitioned_2 0))) /\ ((Znth ((i + 1 ) - l ) partitioned_2 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs_2 (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1 ) ”
  &&  “ (PartitionCopyBack before current_2 partitioned_2 l r (i + 1 ) ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current_2)) current_2 )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current_2)) scratch_current_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2 )
) \/
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (value: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (0 <= l)) (PreH2 : (l <= i)) (PreH3 : (i < r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (l <= mid)) (PreH7 : (mid <= r)) (PreH8 : (mid = (l + zeros ))) (PreH9 : (p = r)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : ((-1) <= (bit - 1 ))) (PreH15 : ((bit - 1 ) < 30)) (PreH16 : (((@Zlength Z) (before)) = n_total)) (PreH17 : (((@Zlength Z) (current)) = n_total)) (PreH18 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH19 : (mid <= ((@Zlength Z) (current)))) (PreH20 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH21 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH22 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH23 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH27 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH28 : ((Znth i scratch_current inhabitant) = ((@Some Z) (value)))) (PreH29 : (value = (Znth (i - l ) partitioned 0))) (PreH30 : (0 <= value)) (PreH31 : (value <= 1000000000)) (PreH32 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH33 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH34 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH35 : (PartitionCopyBack before current partitioned l r i )),
  (IntArray.full a_p ((@Zlength Z) (current)) ((@replace_Znth Z) (i) (value) (current)) )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  EX (counted_costs_2: (@list (@list Z)))  (scratch_current_2: (@list (@option Z)))  (current_2: (@list Z))  (partitioned_2: (@list Z)) ,
  “ (0 <= l) ”
  &&  “ (l <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= r) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (p = r) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) < 30) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength Z) (current_2)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = n_total) ”
  &&  “ (mid <= ((@Zlength Z) (current_2))) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current_2)) = ((@Zlength Z) (current_2))) ”
  &&  “ (((@Zlength Z) (partitioned_2)) = (r - l )) ”
  &&  “ (((@Zlength (@list Z)) (counted_costs_2)) = 30) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs_2 inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs_2 inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs_2 inhabitant) 0)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current_2 0)) /\ ((Znth k current_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current_2)))) -> ((0 <= (Znth k current_2 0)) /\ ((Znth k current_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned_2)))) -> ((0 <= (Znth k partitioned_2 0)) /\ ((Znth k partitioned_2 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current_2 inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned_2 0))))) ”
  &&  “ (((i + 1 ) < r) -> ((((Znth (i + 1 ) scratch_current_2 inhabitant) = ((@Some Z) ((Znth ((i + 1 ) - l ) partitioned_2 0)))) /\ (0 <= (Znth ((i + 1 ) - l ) partitioned_2 0))) /\ ((Znth ((i + 1 ) - l ) partitioned_2 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs_2 (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1 ) ”
  &&  “ (PartitionCopyBack before current_2 partitioned_2 l r (i + 1 ) ) ”
  &&  (IntArray.full a_p ((@Zlength Z) (current_2)) current_2 )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current_2)) scratch_current_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2 )
).

Definition solve_entail_wit_12 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (ones: Z) (after: (@list Z)) (scratch_after: (@list (@option Z))) (cost_after: (@list (@list Z)))  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (SolveEffect current after counted_costs cost_after l mid (bit - 1 ) )) (PreH2 : (CostBound cost_after ((capacity + ((r - l ) * (r - l ) ) ) + ((((bit - 1 ) + 1 ) * (mid - l ) ) * (mid - l ) ) ) )) (PreH3 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < ((@Zlength Z) (current)))) -> ((0 <= (Znth i_2 after 0)) /\ ((Znth i_2 after 0) <= 1000000000)))) (PreH4 : (i >= r)) (PreH5 : (0 <= l)) (PreH6 : (l <= i)) (PreH7 : (i <= r)) (PreH8 : (r <= n_total)) (PreH9 : (n_total <= 300000)) (PreH10 : (l <= mid)) (PreH11 : (mid <= r)) (PreH12 : (mid = (l + zeros ))) (PreH13 : (p = r)) (PreH14 : (0 <= bit)) (PreH15 : (bit < 30)) (PreH16 : (0 <= capacity)) (PreH17 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH18 : ((-1) <= (bit - 1 ))) (PreH19 : ((bit - 1 ) < 30)) (PreH20 : (((@Zlength Z) (before)) = n_total)) (PreH21 : (((@Zlength Z) (current)) = n_total)) (PreH22 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH23 : (mid <= ((@Zlength Z) (current)))) (PreH24 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH25 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH26 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH27 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH31 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH32 : ((i < r) -> ((((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0)))) /\ (0 <= (Znth (i - l ) partitioned 0))) /\ ((Znth (i - l ) partitioned 0) <= 1000000000)))) (PreH33 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH34 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH35 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH36 : (PartitionCopyBack before current partitioned l r i )),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current)) after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_after )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_after )
|--
  EX (partition_before: (@list Z))  (partitioned_2: (@list Z))  (partition_scratch: (@list (@option Z)))  (counted_costs_2: (@list (@list Z)))  (first_after: (@list Z))  (first_scratch: (@list (@option Z)))  (first_cost: (@list (@list Z))) ,
  “ (0 <= l) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (p = r) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) < 30) ”
  &&  “ (((@Zlength Z) (partition_before)) = n_total) ”
  &&  “ (((@Zlength Z) (partitioned_2)) = (r - l )) ”
  &&  “ (((@Zlength (@option Z)) (partition_scratch)) = n_total) ”
  &&  “ (((@Zlength Z) (first_after)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (first_scratch)) = n_total) ”
  &&  “ (((@Zlength (@list Z)) (first_cost)) = 30) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b first_cost inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b first_cost inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b first_cost inhabitant) 0)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k first_after 0)) /\ ((Znth k first_after 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k partition_scratch inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned_2 0))))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones ) ”
  &&  “ (StablePartitionPrefix before partition_scratch l r bit r p 1 ) ”
  &&  “ (PartitionCopyBack before partition_before partitioned_2 l r r ) ”
  &&  “ (SolveEffect partition_before first_after counted_costs_2 first_cost l mid (bit - 1 ) ) ”
  &&  “ (CostBound first_cost ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (first_after)) first_after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (first_after)) first_scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 first_cost )
) \/
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (ones: Z) (after: (@list Z)) (scratch_after: (@list (@option Z))) (cost_after: (@list (@list Z)))  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (SolveEffect current after counted_costs cost_after l mid (bit - 1 ) )) (PreH2 : (CostBound cost_after ((capacity + ((r - l ) * (r - l ) ) ) + ((((bit - 1 ) + 1 ) * (mid - l ) ) * (mid - l ) ) ) )) (PreH3 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < ((@Zlength Z) (current)))) -> ((0 <= (Znth i_2 after 0)) /\ ((Znth i_2 after 0) <= 1000000000)))) (PreH4 : (i >= r)) (PreH5 : (0 <= l)) (PreH6 : (l <= i)) (PreH7 : (i <= r)) (PreH8 : (r <= n_total)) (PreH9 : (n_total <= 300000)) (PreH10 : (l <= mid)) (PreH11 : (mid <= r)) (PreH12 : (mid = (l + zeros ))) (PreH13 : (p = r)) (PreH14 : (0 <= bit)) (PreH15 : (bit < 30)) (PreH16 : (0 <= capacity)) (PreH17 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH18 : ((-1) <= (bit - 1 ))) (PreH19 : ((bit - 1 ) < 30)) (PreH20 : (((@Zlength Z) (before)) = n_total)) (PreH21 : (((@Zlength Z) (current)) = n_total)) (PreH22 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH23 : (mid <= ((@Zlength Z) (current)))) (PreH24 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH25 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH26 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH27 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH31 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH32 : ((i < r) -> ((((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0)))) /\ (0 <= (Znth (i - l ) partitioned 0))) /\ ((Znth (i - l ) partitioned 0) <= 1000000000)))) (PreH33 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH34 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH35 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH36 : (PartitionCopyBack before current partitioned l r i )),
  (IntArray.full a_p ((@Zlength Z) (current)) after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_after )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_after )
|--
  EX (partition_before: (@list Z))  (partitioned_2: (@list Z))  (partition_scratch: (@list (@option Z)))  (counted_costs_2: (@list (@list Z)))  (first_after: (@list Z))  (first_scratch: (@list (@option Z)))  (first_cost: (@list (@list Z))) ,
  “ (0 <= l) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (p = r) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) < 30) ”
  &&  “ (((@Zlength Z) (partition_before)) = n_total) ”
  &&  “ (((@Zlength Z) (partitioned_2)) = (r - l )) ”
  &&  “ (((@Zlength (@option Z)) (partition_scratch)) = n_total) ”
  &&  “ (((@Zlength Z) (first_after)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (first_scratch)) = n_total) ”
  &&  “ (((@Zlength (@list Z)) (first_cost)) = 30) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b first_cost inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b first_cost inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b first_cost inhabitant) 0)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k first_after 0)) /\ ((Znth k first_after 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k partition_scratch inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned_2 0))))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones ) ”
  &&  “ (StablePartitionPrefix before partition_scratch l r bit r p 1 ) ”
  &&  “ (PartitionCopyBack before partition_before partitioned_2 l r r ) ”
  &&  “ (SolveEffect partition_before first_after counted_costs_2 first_cost l mid (bit - 1 ) ) ”
  &&  “ (CostBound first_cost ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) ) ”
  &&  (IntArray.full a_p ((@Zlength Z) (first_after)) first_after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (first_after)) first_scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 first_cost )
).

Definition solve_return_wit_1 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z)  `(Inhabited (@list Z)) (PreH1 : (bit < 0)) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : ((-1) <= bit)) (PreH7 : (bit < 30)) (PreH8 : (((@Zlength Z) (before)) = n_total)) (PreH9 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH10 : (((@Zlength (@list Z)) (cost_before)) = 30)) (PreH11 : (0 <= capacity)) (PreH12 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH13 : (CostBound cost_before capacity )) (PreH14 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0))))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_before )
|--
  EX (after: (@list Z))  (scratch_after: (@list (@option Z)))  (cost_after: (@list (@list Z))) ,
  “ (SolveEffect before after cost_before cost_after l r bit ) ”
  &&  “ (CostBound cost_after (capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i after 0)) /\ ((Znth i after 0) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total after )
  **  (IntArray.mixed_full tmp_p n_total scratch_after )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_after )
) \/
(
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z)  `(Inhabited (@list Z)) (PreH1 : (bit < 0)) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : ((-1) <= bit)) (PreH7 : (bit < 30)) (PreH8 : (((@Zlength Z) (before)) = n_total)) (PreH9 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH10 : (((@Zlength (@list Z)) (cost_before)) = 30)) (PreH11 : (0 <= capacity)) (PreH12 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH13 : (CostBound cost_before capacity )) (PreH14 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0))))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000)))),
  TT && emp 
|--
  “ (CostBound cost_before (capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) ) ”
  &&  “ (SolveEffect before before cost_before cost_before l r bit ) ”
  &&  emp
).

Definition solve_return_wit_1_split_goal_1 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z)  `(Inhabited (@list Z)) (PreH1 : (bit < 0)) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : ((-1) <= bit)) (PreH7 : (bit < 30)) (PreH8 : (((@Zlength Z) (before)) = n_total)) (PreH9 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH10 : (((@Zlength (@list Z)) (cost_before)) = 30)) (PreH11 : (0 <= capacity)) (PreH12 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH13 : (CostBound cost_before capacity )) (PreH14 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0))))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000)))),
  (CostBound cost_before (capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) )
.

Definition solve_return_wit_1_split_goal_2 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z)  `(Inhabited (@list Z)) (PreH1 : (bit < 0)) (PreH2 : (0 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : ((-1) <= bit)) (PreH7 : (bit < 30)) (PreH8 : (((@Zlength Z) (before)) = n_total)) (PreH9 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH10 : (((@Zlength (@list Z)) (cost_before)) = 30)) (PreH11 : (0 <= capacity)) (PreH12 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH13 : (CostBound cost_before capacity )) (PreH14 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0))))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000)))),
  (SolveEffect before before cost_before cost_before l r bit )
.

Definition solve_return_wit_2 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z)  `(Inhabited (@list Z)) (PreH1 : ((r - l ) <= 1)) (PreH2 : (bit >= 0)) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Z) (before)) = n_total)) (PreH10 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH11 : (((@Zlength (@list Z)) (cost_before)) = 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (CostBound cost_before capacity )) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0))))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_before )
|--
  EX (after: (@list Z))  (scratch_after: (@list (@option Z)))  (cost_after: (@list (@list Z))) ,
  “ (SolveEffect before after cost_before cost_after l r bit ) ”
  &&  “ (CostBound cost_after (capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i after 0)) /\ ((Znth i after 0) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total after )
  **  (IntArray.mixed_full tmp_p n_total scratch_after )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_after )
) \/
(
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z)  `(Inhabited (@list Z)) (PreH1 : ((r - l ) <= 1)) (PreH2 : (bit >= 0)) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Z) (before)) = n_total)) (PreH10 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH11 : (((@Zlength (@list Z)) (cost_before)) = 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (CostBound cost_before capacity )) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0))))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000)))),
  TT && emp 
|--
  “ (CostBound cost_before (capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) ) ”
  &&  “ (SolveEffect before before cost_before cost_before l r bit ) ”
  &&  emp
).

Definition solve_return_wit_2_split_goal_1 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z)  `(Inhabited (@list Z)) (PreH1 : ((r - l ) <= 1)) (PreH2 : (bit >= 0)) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Z) (before)) = n_total)) (PreH10 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH11 : (((@Zlength (@list Z)) (cost_before)) = 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (CostBound cost_before capacity )) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0))))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000)))),
  (CostBound cost_before (capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) )
.

Definition solve_return_wit_2_split_goal_2 :=
forall (n_total: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z)  `(Inhabited (@list Z)) (PreH1 : ((r - l ) <= 1)) (PreH2 : (bit >= 0)) (PreH3 : (0 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Z) (before)) = n_total)) (PreH10 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH11 : (((@Zlength (@list Z)) (cost_before)) = 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (CostBound cost_before capacity )) (PreH15 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b cost_before inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b cost_before inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b cost_before inhabitant) 0))))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i before 0)) /\ ((Znth i before 0) <= 1000000000)))),
  (SolveEffect before before cost_before cost_before l r bit )
.

Definition solve_return_wit_3 :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (partition_before: (@list Z)) (partitioned: (@list Z)) (partition_scratch: (@list (@option Z))) (counted_costs: (@list (@list Z))) (first_after: (@list Z)) (first_scratch: (@list (@option Z))) (first_cost: (@list (@list Z))) (mid: Z) (zeros: Z) (p: Z) (ones: Z) (after: (@list Z)) (scratch_after: (@list (@option Z))) (cost_after: (@list (@list Z)))  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (SolveEffect first_after after first_cost cost_after mid r (bit - 1 ) )) (PreH2 : (CostBound cost_after (((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) + ((((bit - 1 ) + 1 ) * (r - mid ) ) * (r - mid ) ) ) )) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (first_after)))) -> ((0 <= (Znth i after 0)) /\ ((Znth i after 0) <= 1000000000)))) (PreH4 : (0 <= l)) (PreH5 : (l <= mid)) (PreH6 : (mid <= r)) (PreH7 : (r <= n_total)) (PreH8 : (n_total <= 300000)) (PreH9 : (mid = (l + zeros ))) (PreH10 : (p = r)) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : ((-1) <= (bit - 1 ))) (PreH16 : ((bit - 1 ) < 30)) (PreH17 : (((@Zlength Z) (partition_before)) = n_total)) (PreH18 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH19 : (((@Zlength (@option Z)) (partition_scratch)) = n_total)) (PreH20 : (((@Zlength Z) (first_after)) = n_total)) (PreH21 : (((@Zlength (@option Z)) (first_scratch)) = n_total)) (PreH22 : (((@Zlength (@list Z)) (first_cost)) = 30)) (PreH23 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b first_cost inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b first_cost inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b first_cost inhabitant) 0))))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k first_after 0)) /\ ((Znth k first_after 0) <= 1000000000)))) (PreH25 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k partition_scratch inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH26 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH27 : (StablePartitionPrefix before partition_scratch l r bit r p 1 )) (PreH28 : (PartitionCopyBack before partition_before partitioned l r r )) (PreH29 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1 ) )) (PreH30 : (CostBound first_cost ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) )),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (first_after)) after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (first_after)) scratch_after )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_after )
|--
  EX (after_2: (@list Z))  (scratch_after_2: (@list (@option Z)))  (cost_after_2: (@list (@list Z))) ,
  “ (SolveEffect before after_2 cost_before cost_after_2 l r bit ) ”
  &&  “ (CostBound cost_after_2 (capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i after_2 0)) /\ ((Znth i after_2 0) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total after_2 )
  **  (IntArray.mixed_full tmp_p n_total scratch_after_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_after_2 )
) \/
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (partition_before: (@list Z)) (partitioned: (@list Z)) (partition_scratch: (@list (@option Z))) (counted_costs: (@list (@list Z))) (first_after: (@list Z)) (first_scratch: (@list (@option Z))) (first_cost: (@list (@list Z))) (mid: Z) (zeros: Z) (p: Z) (ones: Z) (after: (@list Z)) (scratch_after: (@list (@option Z))) (cost_after: (@list (@list Z)))  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (SolveEffect first_after after first_cost cost_after mid r (bit - 1 ) )) (PreH2 : (CostBound cost_after (((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) + ((((bit - 1 ) + 1 ) * (r - mid ) ) * (r - mid ) ) ) )) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (first_after)))) -> ((0 <= (Znth i after 0)) /\ ((Znth i after 0) <= 1000000000)))) (PreH4 : (0 <= l)) (PreH5 : (l <= mid)) (PreH6 : (mid <= r)) (PreH7 : (r <= n_total)) (PreH8 : (n_total <= 300000)) (PreH9 : (mid = (l + zeros ))) (PreH10 : (p = r)) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : ((-1) <= (bit - 1 ))) (PreH16 : ((bit - 1 ) < 30)) (PreH17 : (((@Zlength Z) (partition_before)) = n_total)) (PreH18 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH19 : (((@Zlength (@option Z)) (partition_scratch)) = n_total)) (PreH20 : (((@Zlength Z) (first_after)) = n_total)) (PreH21 : (((@Zlength (@option Z)) (first_scratch)) = n_total)) (PreH22 : (((@Zlength (@list Z)) (first_cost)) = 30)) (PreH23 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b first_cost inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b first_cost inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b first_cost inhabitant) 0))))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k first_after 0)) /\ ((Znth k first_after 0) <= 1000000000)))) (PreH25 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k partition_scratch inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH26 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH27 : (StablePartitionPrefix before partition_scratch l r bit r p 1 )) (PreH28 : (PartitionCopyBack before partition_before partitioned l r r )) (PreH29 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1 ) )) (PreH30 : (CostBound first_cost ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) )),
  (IntArray.full a_p ((@Zlength Z) (first_after)) after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (first_after)) scratch_after )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_after )
|--
  EX (after_2: (@list Z))  (scratch_after_2: (@list (@option Z)))  (cost_after_2: (@list (@list Z))) ,
  “ (SolveEffect before after_2 cost_before cost_after_2 l r bit ) ”
  &&  “ (CostBound cost_after_2 (capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n_total)) -> ((0 <= (Znth i after_2 0)) /\ ((Znth i after_2 0) <= 1000000000))) ”
  &&  (IntArray.full a_p n_total after_2 )
  **  (IntArray.mixed_full tmp_p n_total scratch_after_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_after_2 )
).

Definition solve_partial_solve_wit_1 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (scratch: (@list (@option Z))) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (current_costs: (@list (@list Z))) (i: Z) (zeros: Z) (ones: Z)  `(Inhabited (@list Z)) (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (0 <= bit)) (PreH8 : (bit < 30)) (PreH9 : (0 <= capacity)) (PreH10 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH11 : (((@Zlength Z) (before)) = n_total)) (PreH12 : (((@Zlength (@option Z)) (scratch)) = n_total)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH14 : (0 <= zeros)) (PreH15 : (0 <= ones)) (PreH16 : ((zeros + ones ) = (i - l ))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones )) (PreH20 : (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) )),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
|--
  “ (i < r) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (0 <= zeros) ”
  &&  “ (0 <= ones) ”
  &&  “ ((zeros + ones ) = (i - l )) ”
  &&  “ (zeros <= n_total) ”
  &&  “ (ones <= n_total) ”
  &&  “ (SolveCountPrefix before cost_before current_costs l i bit zeros ones ) ”
  &&  “ (CostBound current_costs (capacity + ((i - l ) * (i - l ) ) ) ) ”
  &&  (((a_p + (i * sizeof(INT)))) # Int  |-> (Znth i before 0))
  **  (IntArray.missing_i a_p i 0 n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch )
  **  (Int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (@list Z)) (0) (bit) (current_costs)) )
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth bit current_costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (bit * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth bit current_costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((bit + 1 ) * (2 * sizeof(INT64)))) ((30 - bit ) - 1 ) 2 ((@sublist (@list Z)) ((bit + 1 )) (30) (current_costs)) )
.

Definition solve_partial_solve_wit_2 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : (0 <= bit)) (PreH10 : (bit < 30)) (PreH11 : (0 <= capacity)) (PreH12 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH13 : (((@Zlength Z) (before)) = n_total)) (PreH14 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH17 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (i < r) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= p) ”
  &&  “ (p <= i) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current l r bit i p 0 ) ”
  &&  (((a_p + (i * sizeof(INT)))) # Int  |-> (Znth i before 0))
  **  (IntArray.missing_i a_p i 0 n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
.

Definition solve_partial_solve_wit_3 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)) (PreH2 : (i < r)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (((@Zlength Z) (before)) = n_total)) (PreH15 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH18 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (IntArray.full a_p n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0) ”
  &&  “ (i < r) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= p) ”
  &&  “ (p <= i) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current l r bit i p 0 ) ”
  &&  (((a_p + (i * sizeof(INT)))) # Int  |-> (Znth i before 0))
  **  (IntArray.missing_i a_p i 0 n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
.

Definition solve_partial_solve_wit_4 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (p: Z) (ones: Z) (zeros: Z)  (PreH1 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0)) (PreH2 : (i < r)) (PreH3 : (0 <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : (((@Zlength Z) (before)) = n_total)) (PreH15 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH18 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p 0 )),
  (IntArray.full a_p n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ ((Z.land (Z.shiftr (Znth i before 0) bit) 1) = 0) ”
  &&  “ (i < r) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= p) ”
  &&  “ (p <= i) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current l r bit i p 0 ) ”
  &&  (((tmp_p + (p * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i tmp_p p 0 n_total scratch_current )
  **  (IntArray.full a_p n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
.

Definition solve_partial_solve_wit_5 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (i < r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros ))) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : (((@Zlength Z) (before)) = n_total)) (PreH16 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH19 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1 )),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p n_total before )
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (i < r) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= p) ”
  &&  “ (p <= r) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current l r bit i p 1 ) ”
  &&  (((a_p + (i * sizeof(INT)))) # Int  |-> (Znth i before 0))
  **  (IntArray.missing_i a_p i 0 n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
.

Definition solve_partial_solve_wit_6 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (p < r)) (PreH2 : (ones <= INT64_MAX)) (PreH3 : (zeros <= INT64_MAX)) (PreH4 : (ones >= INT64_MIN)) (PreH5 : (zeros >= INT64_MIN)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : (0 <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros ))) (PreH24 : (0 <= bit)) (PreH25 : (bit < 30)) (PreH26 : (0 <= capacity)) (PreH27 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH28 : (((@Zlength Z) (before)) = n_total)) (PreH29 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH32 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH34 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (p < r) ”
  &&  “ (ones <= INT64_MAX) ”
  &&  “ (zeros <= INT64_MAX) ”
  &&  “ (ones >= INT64_MIN) ”
  &&  “ (zeros >= INT64_MIN) ”
  &&  “ (mid <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (bit <= INT_MAX) ”
  &&  “ (l <= INT_MAX) ”
  &&  “ (mid >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (bit >= INT_MIN) ”
  &&  “ (l >= INT_MIN) ”
  &&  “ (i < r) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= p) ”
  &&  “ (p <= r) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current l r bit i p 1 ) ”
  &&  “ ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0) ”
  &&  (((a_p + (i * sizeof(INT)))) # Int  |-> (Znth i before 0))
  **  (IntArray.missing_i a_p i 0 n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
.

Definition solve_partial_solve_wit_7 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (i: Z) (mid: Z) (p: Z) (zeros: Z) (ones: Z)  (PreH1 : (p < r)) (PreH2 : (ones <= INT64_MAX)) (PreH3 : (zeros <= INT64_MAX)) (PreH4 : (ones >= INT64_MIN)) (PreH5 : (zeros >= INT64_MIN)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : (0 <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros ))) (PreH24 : (0 <= bit)) (PreH25 : (bit < 30)) (PreH26 : (0 <= capacity)) (PreH27 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH28 : (((@Zlength Z) (before)) = n_total)) (PreH29 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH32 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1 )) (PreH34 : ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0)),
  (IntArray.full a_p n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p n_total scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (p < r) ”
  &&  “ (ones <= INT64_MAX) ”
  &&  “ (zeros <= INT64_MAX) ”
  &&  “ (ones >= INT64_MIN) ”
  &&  “ (zeros >= INT64_MIN) ”
  &&  “ (mid <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (bit <= INT_MAX) ”
  &&  “ (l <= INT_MAX) ”
  &&  “ (mid >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (bit >= INT_MIN) ”
  &&  “ (l >= INT_MIN) ”
  &&  “ (i < r) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= p) ”
  &&  “ (p <= r) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current)) = n_total) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k before 0)) /\ ((Znth k before 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current l r bit i p 1 ) ”
  &&  “ ((Z.land (Z.shiftr (Znth i before 0) bit) 1) <> 0) ”
  &&  (((tmp_p + (p * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i tmp_p p 0 n_total scratch_current )
  **  (IntArray.full a_p n_total before )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
.

Definition solve_partial_solve_wit_8 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (value: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (0 <= l)) (PreH2 : (l <= i)) (PreH3 : (i < r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (l <= mid)) (PreH7 : (mid <= r)) (PreH8 : (mid = (l + zeros ))) (PreH9 : (p = r)) (PreH10 : (0 <= bit)) (PreH11 : (bit < 30)) (PreH12 : (0 <= capacity)) (PreH13 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH14 : ((-1) <= (bit - 1 ))) (PreH15 : ((bit - 1 ) < 30)) (PreH16 : (((@Zlength Z) (before)) = n_total)) (PreH17 : (((@Zlength Z) (current)) = n_total)) (PreH18 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH19 : (mid <= ((@Zlength Z) (current)))) (PreH20 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH21 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH22 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH23 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH27 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH28 : ((Znth i scratch_current inhabitant) = ((@Some Z) (value)))) (PreH29 : (value = (Znth (i - l ) partitioned 0))) (PreH30 : (0 <= value)) (PreH31 : (value <= 1000000000)) (PreH32 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH33 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH34 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH35 : (PartitionCopyBack before current partitioned l r i )),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current)) current )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i < r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= r) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (p = r) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) < 30) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength Z) (current)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current)) = n_total) ”
  &&  “ (mid <= ((@Zlength Z) (current))) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current))) ”
  &&  “ (((@Zlength Z) (partitioned)) = (r - l )) ”
  &&  “ (((@Zlength (@list Z)) (counted_costs)) = 30) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0))))) ”
  &&  “ ((Znth i scratch_current inhabitant) = ((@Some Z) (value))) ”
  &&  “ (value = (Znth (i - l ) partitioned 0)) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 1000000000) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current l r bit r p 1 ) ”
  &&  “ (PartitionCopyBack before current partitioned l r i ) ”
  &&  (((a_p + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a_p i 0 ((@Zlength Z) (current)) current )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
.

Definition solve_partial_solve_wit_9_pure :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (i >= r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= r)) (PreH9 : (mid = (l + zeros ))) (PreH10 : (p = r)) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : ((-1) <= (bit - 1 ))) (PreH16 : ((bit - 1 ) < 30)) (PreH17 : (((@Zlength Z) (before)) = n_total)) (PreH18 : (((@Zlength Z) (current)) = n_total)) (PreH19 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH20 : (mid <= ((@Zlength Z) (current)))) (PreH21 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH22 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH23 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH24 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH28 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH29 : ((i < r) -> ((((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0)))) /\ (0 <= (Znth (i - l ) partitioned 0))) /\ ((Znth (i - l ) partitioned 0) <= 1000000000)))) (PreH30 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH31 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH32 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH33 : (PartitionCopyBack before current partitioned l r i )),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current)) current )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (((capacity + ((r - l ) * (r - l ) ) ) + ((((bit - 1 ) + 1 ) * ((l + zeros ) - l ) ) * ((l + zeros ) - l ) ) ) <= INT64_MAX) ”
  &&  “ (0 <= (capacity + ((r - l ) * (r - l ) ) )) ”
) \/
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (ones <= INT64_MAX)) (PreH2 : (zeros <= INT64_MAX)) (PreH3 : (ones >= INT64_MIN)) (PreH4 : (zeros >= INT64_MIN)) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (bit <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (p >= INT_MIN)) (PreH11 : (mid >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (r >= INT_MIN)) (PreH14 : (l >= INT_MIN)) (PreH15 : (i >= r)) (PreH16 : (0 <= l)) (PreH17 : (l <= i)) (PreH18 : (i <= r)) (PreH19 : (r <= n_total)) (PreH20 : (n_total <= 300000)) (PreH21 : (l <= mid)) (PreH22 : (mid <= r)) (PreH23 : (mid = (l + zeros ))) (PreH24 : (p = r)) (PreH25 : (0 <= bit)) (PreH26 : (bit < 30)) (PreH27 : (0 <= capacity)) (PreH28 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH29 : ((-1) <= (bit - 1 ))) (PreH30 : ((bit - 1 ) < 30)) (PreH31 : (((@Zlength Z) (before)) = n_total)) (PreH32 : (((@Zlength Z) (current)) = n_total)) (PreH33 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH34 : (mid <= ((@Zlength Z) (current)))) (PreH35 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH36 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH37 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH38 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH40 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH43 : ((i < r) -> ((((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0)))) /\ (0 <= (Znth (i - l ) partitioned 0))) /\ ((Znth (i - l ) partitioned 0) <= 1000000000)))) (PreH44 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH45 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH46 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH47 : (PartitionCopyBack before current partitioned l r i )),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current)) current )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (0 <= (capacity + ((r - l ) * (r - l ) ) )) ”
  &&  “ (((capacity + ((r - l ) * (r - l ) ) ) + ((((bit - 1 ) + 1 ) * ((l + zeros ) - l ) ) * ((l + zeros ) - l ) ) ) <= INT64_MAX) ”
).

Definition solve_partial_solve_wit_9_pure_split_goal_1 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (ones <= INT64_MAX)) (PreH2 : (zeros <= INT64_MAX)) (PreH3 : (ones >= INT64_MIN)) (PreH4 : (zeros >= INT64_MIN)) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (bit <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (p >= INT_MIN)) (PreH11 : (mid >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (r >= INT_MIN)) (PreH14 : (l >= INT_MIN)) (PreH15 : (i >= r)) (PreH16 : (0 <= l)) (PreH17 : (l <= i)) (PreH18 : (i <= r)) (PreH19 : (r <= n_total)) (PreH20 : (n_total <= 300000)) (PreH21 : (l <= mid)) (PreH22 : (mid <= r)) (PreH23 : (mid = (l + zeros ))) (PreH24 : (p = r)) (PreH25 : (0 <= bit)) (PreH26 : (bit < 30)) (PreH27 : (0 <= capacity)) (PreH28 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH29 : ((-1) <= (bit - 1 ))) (PreH30 : ((bit - 1 ) < 30)) (PreH31 : (((@Zlength Z) (before)) = n_total)) (PreH32 : (((@Zlength Z) (current)) = n_total)) (PreH33 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH34 : (mid <= ((@Zlength Z) (current)))) (PreH35 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH36 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH37 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH38 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH40 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH43 : ((i < r) -> ((((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0)))) /\ (0 <= (Znth (i - l ) partitioned 0))) /\ ((Znth (i - l ) partitioned 0) <= 1000000000)))) (PreH44 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH45 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH46 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH47 : (PartitionCopyBack before current partitioned l r i )),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current)) current )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (0 <= (capacity + ((r - l ) * (r - l ) ) )) ”
.

Definition solve_partial_solve_wit_9_pure_split_goal_2 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (ones <= INT64_MAX)) (PreH2 : (zeros <= INT64_MAX)) (PreH3 : (ones >= INT64_MIN)) (PreH4 : (zeros >= INT64_MIN)) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (bit <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (p >= INT_MIN)) (PreH11 : (mid >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (r >= INT_MIN)) (PreH14 : (l >= INT_MIN)) (PreH15 : (i >= r)) (PreH16 : (0 <= l)) (PreH17 : (l <= i)) (PreH18 : (i <= r)) (PreH19 : (r <= n_total)) (PreH20 : (n_total <= 300000)) (PreH21 : (l <= mid)) (PreH22 : (mid <= r)) (PreH23 : (mid = (l + zeros ))) (PreH24 : (p = r)) (PreH25 : (0 <= bit)) (PreH26 : (bit < 30)) (PreH27 : (0 <= capacity)) (PreH28 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH29 : ((-1) <= (bit - 1 ))) (PreH30 : ((bit - 1 ) < 30)) (PreH31 : (((@Zlength Z) (before)) = n_total)) (PreH32 : (((@Zlength Z) (current)) = n_total)) (PreH33 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH34 : (mid <= ((@Zlength Z) (current)))) (PreH35 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH36 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH37 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH38 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH40 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH42 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH43 : ((i < r) -> ((((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0)))) /\ (0 <= (Znth (i - l ) partitioned 0))) /\ ((Znth (i - l ) partitioned 0) <= 1000000000)))) (PreH44 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH45 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH46 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH47 : (PartitionCopyBack before current partitioned l r i )),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current)) current )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (((capacity + ((r - l ) * (r - l ) ) ) + ((((bit - 1 ) + 1 ) * ((l + zeros ) - l ) ) * ((l + zeros ) - l ) ) ) <= INT64_MAX) ”
.

Definition solve_partial_solve_wit_9_aux :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (counted_costs: (@list (@list Z))) (scratch_current: (@list (@option Z))) (current: (@list Z)) (partitioned: (@list Z)) (i: Z) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (i >= r)) (PreH2 : (0 <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= r)) (PreH9 : (mid = (l + zeros ))) (PreH10 : (p = r)) (PreH11 : (0 <= bit)) (PreH12 : (bit < 30)) (PreH13 : (0 <= capacity)) (PreH14 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH15 : ((-1) <= (bit - 1 ))) (PreH16 : ((bit - 1 ) < 30)) (PreH17 : (((@Zlength Z) (before)) = n_total)) (PreH18 : (((@Zlength Z) (current)) = n_total)) (PreH19 : (((@Zlength (@option Z)) (scratch_current)) = n_total)) (PreH20 : (mid <= ((@Zlength Z) (current)))) (PreH21 : (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current)))) (PreH22 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH23 : (((@Zlength (@list Z)) (counted_costs)) = 30)) (PreH24 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0))))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000)))) (PreH28 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH29 : ((i < r) -> ((((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0)))) /\ (0 <= (Znth (i - l ) partitioned 0))) /\ ((Znth (i - l ) partitioned 0) <= 1000000000)))) (PreH30 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH31 : (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) )) (PreH32 : (StablePartitionPrefix before scratch_current l r bit r p 1 )) (PreH33 : (PartitionCopyBack before current partitioned l r i )),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current)) current )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
|--
  “ (0 <= l) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= ((@Zlength Z) (current))) ”
  &&  “ (((@Zlength Z) (current)) <= 300000) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) < 30) ”
  &&  “ (((@Zlength Z) (current)) = ((@Zlength Z) (current))) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current))) ”
  &&  “ (((@Zlength (@list Z)) (counted_costs)) = 30) ”
  &&  “ (0 <= (capacity + ((r - l ) * (r - l ) ) )) ”
  &&  “ (((capacity + ((r - l ) * (r - l ) ) ) + ((((bit - 1 ) + 1 ) * (mid - l ) ) * (mid - l ) ) ) <= INT64_MAX) ”
  &&  “ (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0)))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < ((@Zlength Z) (current)))) -> ((0 <= (Znth i_2 current 0)) /\ ((Znth i_2 current 0) <= 1000000000))) ”
  &&  “ (i >= r) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= i) ”
  &&  “ (i <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= r) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (p = r) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) < 30) ”
  &&  “ (((@Zlength Z) (before)) = n_total) ”
  &&  “ (((@Zlength Z) (current)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current)) = n_total) ”
  &&  “ (mid <= ((@Zlength Z) (current))) ”
  &&  “ (((@Zlength (@option Z)) (scratch_current)) = ((@Zlength Z) (current))) ”
  &&  “ (((@Zlength Z) (partitioned)) = (r - l )) ”
  &&  “ (((@Zlength (@list Z)) (counted_costs)) = 30) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b counted_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b counted_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b counted_costs inhabitant) 0)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (current)))) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (partitioned)))) -> ((0 <= (Znth k partitioned 0)) /\ ((Znth k partitioned 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k scratch_current inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0))))) ”
  &&  “ ((i < r) -> ((((Znth i scratch_current inhabitant) = ((@Some Z) ((Znth (i - l ) partitioned 0)))) /\ (0 <= (Znth (i - l ) partitioned 0))) /\ ((Znth (i - l ) partitioned 0) <= 1000000000))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones ) ”
  &&  “ (CostBound counted_costs (capacity + ((r - l ) * (r - l ) ) ) ) ”
  &&  “ (StablePartitionPrefix before scratch_current l r bit r p 1 ) ”
  &&  “ (PartitionCopyBack before current partitioned l r i ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (current)) current )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (current)) scratch_current )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 counted_costs )
.

Definition solve_partial_solve_wit_9 := solve_partial_solve_wit_9_pure -> solve_partial_solve_wit_9_aux.

Definition solve_partial_solve_wit_10_pure :=
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (partition_before: (@list Z)) (partitioned: (@list Z)) (partition_scratch: (@list (@option Z))) (counted_costs: (@list (@list Z))) (first_after: (@list Z)) (first_scratch: (@list (@option Z))) (first_cost: (@list (@list Z))) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (0 <= l)) (PreH2 : (l <= mid)) (PreH3 : (mid <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (mid = (l + zeros ))) (PreH7 : (p = r)) (PreH8 : (0 <= bit)) (PreH9 : (bit < 30)) (PreH10 : (0 <= capacity)) (PreH11 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH12 : ((-1) <= (bit - 1 ))) (PreH13 : ((bit - 1 ) < 30)) (PreH14 : (((@Zlength Z) (partition_before)) = n_total)) (PreH15 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH16 : (((@Zlength (@option Z)) (partition_scratch)) = n_total)) (PreH17 : (((@Zlength Z) (first_after)) = n_total)) (PreH18 : (((@Zlength (@option Z)) (first_scratch)) = n_total)) (PreH19 : (((@Zlength (@list Z)) (first_cost)) = 30)) (PreH20 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b first_cost inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b first_cost inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b first_cost inhabitant) 0))))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k first_after 0)) /\ ((Znth k first_after 0) <= 1000000000)))) (PreH22 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k partition_scratch inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH23 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH24 : (StablePartitionPrefix before partition_scratch l r bit r p 1 )) (PreH25 : (PartitionCopyBack before partition_before partitioned l r r )) (PreH26 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1 ) )) (PreH27 : (CostBound first_cost ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) )),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (first_after)) first_after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (first_after)) first_scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 first_cost )
|--
  “ ((((capacity + ((r - l ) * (r - l ) ) ) + ((bit * ((l + zeros ) - l ) ) * ((l + zeros ) - l ) ) ) + ((((bit - 1 ) + 1 ) * (r - (l + zeros ) ) ) * (r - (l + zeros ) ) ) ) <= INT64_MAX) ”
  &&  “ (0 <= ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * ((l + zeros ) - l ) ) * ((l + zeros ) - l ) ) )) ”
) \/
(
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (partition_before: (@list Z)) (partitioned: (@list Z)) (partition_scratch: (@list (@option Z))) (counted_costs: (@list (@list Z))) (first_after: (@list Z)) (first_scratch: (@list (@option Z))) (first_cost: (@list (@list Z))) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (ones <= INT64_MAX)) (PreH2 : (zeros <= INT64_MAX)) (PreH3 : (ones >= INT64_MIN)) (PreH4 : (zeros >= INT64_MIN)) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (bit <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (p >= INT_MIN)) (PreH11 : (mid >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (r >= INT_MIN)) (PreH14 : (l >= INT_MIN)) (PreH15 : (0 <= l)) (PreH16 : (l <= mid)) (PreH17 : (mid <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (mid = (l + zeros ))) (PreH21 : (p = r)) (PreH22 : (0 <= bit)) (PreH23 : (bit < 30)) (PreH24 : (0 <= capacity)) (PreH25 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH26 : ((-1) <= (bit - 1 ))) (PreH27 : ((bit - 1 ) < 30)) (PreH28 : (((@Zlength Z) (partition_before)) = n_total)) (PreH29 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH30 : (((@Zlength (@option Z)) (partition_scratch)) = n_total)) (PreH31 : (((@Zlength Z) (first_after)) = n_total)) (PreH32 : (((@Zlength (@option Z)) (first_scratch)) = n_total)) (PreH33 : (((@Zlength (@list Z)) (first_cost)) = 30)) (PreH34 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b first_cost inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b first_cost inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b first_cost inhabitant) 0))))) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k first_after 0)) /\ ((Znth k first_after 0) <= 1000000000)))) (PreH36 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k partition_scratch inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH37 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH38 : (StablePartitionPrefix before partition_scratch l r bit r p 1 )) (PreH39 : (PartitionCopyBack before partition_before partitioned l r r )) (PreH40 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1 ) )) (PreH41 : (CostBound first_cost ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) )),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (first_after)) first_after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (first_after)) first_scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 first_cost )
|--
  “ (0 <= ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * ((l + zeros ) - l ) ) * ((l + zeros ) - l ) ) )) ”
  &&  “ ((((capacity + ((r - l ) * (r - l ) ) ) + ((bit * ((l + zeros ) - l ) ) * ((l + zeros ) - l ) ) ) + ((((bit - 1 ) + 1 ) * (r - (l + zeros ) ) ) * (r - (l + zeros ) ) ) ) <= INT64_MAX) ”
).

Definition solve_partial_solve_wit_10_pure_split_goal_1 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (partition_before: (@list Z)) (partitioned: (@list Z)) (partition_scratch: (@list (@option Z))) (counted_costs: (@list (@list Z))) (first_after: (@list Z)) (first_scratch: (@list (@option Z))) (first_cost: (@list (@list Z))) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (ones <= INT64_MAX)) (PreH2 : (zeros <= INT64_MAX)) (PreH3 : (ones >= INT64_MIN)) (PreH4 : (zeros >= INT64_MIN)) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (bit <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (p >= INT_MIN)) (PreH11 : (mid >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (r >= INT_MIN)) (PreH14 : (l >= INT_MIN)) (PreH15 : (0 <= l)) (PreH16 : (l <= mid)) (PreH17 : (mid <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (mid = (l + zeros ))) (PreH21 : (p = r)) (PreH22 : (0 <= bit)) (PreH23 : (bit < 30)) (PreH24 : (0 <= capacity)) (PreH25 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH26 : ((-1) <= (bit - 1 ))) (PreH27 : ((bit - 1 ) < 30)) (PreH28 : (((@Zlength Z) (partition_before)) = n_total)) (PreH29 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH30 : (((@Zlength (@option Z)) (partition_scratch)) = n_total)) (PreH31 : (((@Zlength Z) (first_after)) = n_total)) (PreH32 : (((@Zlength (@option Z)) (first_scratch)) = n_total)) (PreH33 : (((@Zlength (@list Z)) (first_cost)) = 30)) (PreH34 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b first_cost inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b first_cost inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b first_cost inhabitant) 0))))) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k first_after 0)) /\ ((Znth k first_after 0) <= 1000000000)))) (PreH36 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k partition_scratch inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH37 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH38 : (StablePartitionPrefix before partition_scratch l r bit r p 1 )) (PreH39 : (PartitionCopyBack before partition_before partitioned l r r )) (PreH40 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1 ) )) (PreH41 : (CostBound first_cost ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) )),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (first_after)) first_after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (first_after)) first_scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 first_cost )
|--
  “ (0 <= ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * ((l + zeros ) - l ) ) * ((l + zeros ) - l ) ) )) ”
.

Definition solve_partial_solve_wit_10_pure_split_goal_2 :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (partition_before: (@list Z)) (partitioned: (@list Z)) (partition_scratch: (@list (@option Z))) (counted_costs: (@list (@list Z))) (first_after: (@list Z)) (first_scratch: (@list (@option Z))) (first_cost: (@list (@list Z))) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (ones <= INT64_MAX)) (PreH2 : (zeros <= INT64_MAX)) (PreH3 : (ones >= INT64_MIN)) (PreH4 : (zeros >= INT64_MIN)) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (bit <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (p >= INT_MIN)) (PreH11 : (mid >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (r >= INT_MIN)) (PreH14 : (l >= INT_MIN)) (PreH15 : (0 <= l)) (PreH16 : (l <= mid)) (PreH17 : (mid <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (mid = (l + zeros ))) (PreH21 : (p = r)) (PreH22 : (0 <= bit)) (PreH23 : (bit < 30)) (PreH24 : (0 <= capacity)) (PreH25 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH26 : ((-1) <= (bit - 1 ))) (PreH27 : ((bit - 1 ) < 30)) (PreH28 : (((@Zlength Z) (partition_before)) = n_total)) (PreH29 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH30 : (((@Zlength (@option Z)) (partition_scratch)) = n_total)) (PreH31 : (((@Zlength Z) (first_after)) = n_total)) (PreH32 : (((@Zlength (@option Z)) (first_scratch)) = n_total)) (PreH33 : (((@Zlength (@list Z)) (first_cost)) = 30)) (PreH34 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b first_cost inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b first_cost inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b first_cost inhabitant) 0))))) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k first_after 0)) /\ ((Znth k first_after 0) <= 1000000000)))) (PreH36 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k partition_scratch inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH37 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH38 : (StablePartitionPrefix before partition_scratch l r bit r p 1 )) (PreH39 : (PartitionCopyBack before partition_before partitioned l r r )) (PreH40 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1 ) )) (PreH41 : (CostBound first_cost ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) )),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "zeros" ) )) # Int64  |-> zeros)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ones" ) )) # Int64  |-> ones)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (first_after)) first_after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (first_after)) first_scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 first_cost )
|--
  “ ((((capacity + ((r - l ) * (r - l ) ) ) + ((bit * ((l + zeros ) - l ) ) * ((l + zeros ) - l ) ) ) + ((((bit - 1 ) + 1 ) * (r - (l + zeros ) ) ) * (r - (l + zeros ) ) ) ) <= INT64_MAX) ”
.

Definition solve_partial_solve_wit_10_aux :=
forall (n_total: Z) (a_p: Z) (tmp_p: Z) (capacity: Z) (before: (@list Z)) (cost_before: (@list (@list Z))) (l: Z) (r: Z) (bit: Z) (partition_before: (@list Z)) (partitioned: (@list Z)) (partition_scratch: (@list (@option Z))) (counted_costs: (@list (@list Z))) (first_after: (@list Z)) (first_scratch: (@list (@option Z))) (first_cost: (@list (@list Z))) (mid: Z) (zeros: Z) (p: Z) (ones: Z)  `(Inhabited (@list Z)) `(Inhabited (@option Z)) (PreH1 : (0 <= l)) (PreH2 : (l <= mid)) (PreH3 : (mid <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (mid = (l + zeros ))) (PreH7 : (p = r)) (PreH8 : (0 <= bit)) (PreH9 : (bit < 30)) (PreH10 : (0 <= capacity)) (PreH11 : ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX)) (PreH12 : ((-1) <= (bit - 1 ))) (PreH13 : ((bit - 1 ) < 30)) (PreH14 : (((@Zlength Z) (partition_before)) = n_total)) (PreH15 : (((@Zlength Z) (partitioned)) = (r - l ))) (PreH16 : (((@Zlength (@option Z)) (partition_scratch)) = n_total)) (PreH17 : (((@Zlength Z) (first_after)) = n_total)) (PreH18 : (((@Zlength (@option Z)) (first_scratch)) = n_total)) (PreH19 : (((@Zlength (@list Z)) (first_cost)) = 30)) (PreH20 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b first_cost inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b first_cost inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b first_cost inhabitant) 0))))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k first_after 0)) /\ ((Znth k first_after 0) <= 1000000000)))) (PreH22 : forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k partition_scratch inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0)))))) (PreH23 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones )) (PreH24 : (StablePartitionPrefix before partition_scratch l r bit r p 1 )) (PreH25 : (PartitionCopyBack before partition_before partitioned l r r )) (PreH26 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1 ) )) (PreH27 : (CostBound first_cost ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) )),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (first_after)) first_after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (first_after)) first_scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 first_cost )
|--
  “ (0 <= mid) ”
  &&  “ (mid <= r) ”
  &&  “ (r <= ((@Zlength Z) (first_after))) ”
  &&  “ (((@Zlength Z) (first_after)) <= 300000) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) < 30) ”
  &&  “ (((@Zlength Z) (first_after)) = ((@Zlength Z) (first_after))) ”
  &&  “ (((@Zlength (@option Z)) (first_scratch)) = ((@Zlength Z) (first_after))) ”
  &&  “ (((@Zlength (@list Z)) (first_cost)) = 30) ”
  &&  “ (0 <= ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) )) ”
  &&  “ ((((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) + ((((bit - 1 ) + 1 ) * (r - mid ) ) * (r - mid ) ) ) <= INT64_MAX) ”
  &&  “ (CostBound first_cost ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) ) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b first_cost inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b first_cost inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b first_cost inhabitant) 0)))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (first_after)))) -> ((0 <= (Znth i first_after 0)) /\ ((Znth i first_after 0) <= 1000000000))) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= mid) ”
  &&  “ (mid <= r) ”
  &&  “ (r <= n_total) ”
  &&  “ (n_total <= 300000) ”
  &&  “ (mid = (l + zeros )) ”
  &&  “ (p = r) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit < 30) ”
  &&  “ (0 <= capacity) ”
  &&  “ ((capacity + (((bit + 1 ) * (r - l ) ) * (r - l ) ) ) <= INT64_MAX) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) < 30) ”
  &&  “ (((@Zlength Z) (partition_before)) = n_total) ”
  &&  “ (((@Zlength Z) (partitioned)) = (r - l )) ”
  &&  “ (((@Zlength (@option Z)) (partition_scratch)) = n_total) ”
  &&  “ (((@Zlength Z) (first_after)) = n_total) ”
  &&  “ (((@Zlength (@option Z)) (first_scratch)) = n_total) ”
  &&  “ (((@Zlength (@list Z)) (first_cost)) = 30) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b first_cost inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b first_cost inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b first_cost inhabitant) 0)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n_total)) -> ((0 <= (Znth k first_after 0)) /\ ((Znth k first_after 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((l <= k) /\ (k < r)) -> ((Znth k partition_scratch inhabitant) = ((@Some Z) ((Znth (k - l ) partitioned 0))))) ”
  &&  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones ) ”
  &&  “ (StablePartitionPrefix before partition_scratch l r bit r p 1 ) ”
  &&  “ (PartitionCopyBack before partition_before partitioned l r r ) ”
  &&  “ (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1 ) ) ”
  &&  “ (CostBound first_cost ((capacity + ((r - l ) * (r - l ) ) ) + ((bit * (mid - l ) ) * (mid - l ) ) ) ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (first_after)) first_after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (first_after)) first_scratch )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 first_cost )
.

Definition solve_partial_solve_wit_10 := solve_partial_solve_wit_10_pure -> solve_partial_solve_wit_10_aux.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (retval: Z) (cells: (@list (@option Z))) (retval_2: Z) (cells_2: (@list (@option Z)))  (PreH1 : (retval_2 <> 0)) (PreH2 : (((@Zlength (@option Z)) (cells_2)) = n)) (PreH3 : (retval <> 0)) (PreH4 : (((@Zlength (@option Z)) (cells)) = n)) (PreH5 : (1 <= ((@Zlength Z) (input_values)))) (PreH6 : (((@Zlength Z) (input_values)) <= 300000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i input_values 0)) /\ ((Znth i input_values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (input_values)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.mixed_full retval_2 n cells_2 )
  **  (IntArray.mixed_full retval n cells )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  (IntArray.full input n input_values )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> retval)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_2)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (a_cells: (@list (@option Z))) (tmp_cells: (@list (@option Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (@option Z)) (a_cells)) = n)) (PreH9 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i )),
  (IntArray.mixed_full a_p n ((@replace_Znth (@option Z)) (i) (((@Some Z) ((Znth i input_values 0)))) (a_cells)) )
  **  (IntArray.full input n input_values )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_3 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (a_cells: (@list (@option Z))) (tmp_cells: (@list (@option Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (@option Z)) (a_cells)) = n)) (PreH9 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i )),
  (IntArray.mixed_full a_p n ((@replace_Znth (@option Z)) (i) (((@Some Z) ((Znth i input_values 0)))) (a_cells)) )
  **  (IntArray.full input n input_values )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (a_cells: (@list (@option Z))) (tmp_cells: (@list (@option Z))) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (@option Z)) (a_cells)) = n)) (PreH9 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  (IntArray.full input n input_values )
  **  (IntArray.mixed_full a_p n a_cells )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (cost_cells: (@list (@list (@option Z)))) (zero_rows: (@list (@list Z))) (b: Z)  `(Inhabited (@list Z)) (PreH1 : (n = ((@Zlength Z) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH5 : (0 <= b)) (PreH6 : (b <= 30)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (@list Z)) (zero_rows)) = b)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < b)) -> (((((@Zlength Z) ((Znth row zero_rows inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows inhabitant) 0) = 0)))) (PreH10 : (ZeroCostPrefix cost_cells b )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n input_values )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 zero_rows )
  **  (Int64Array2.undef_full (( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) (30 - b ) 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (30 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 30) ”
.

Definition solver_safety_wit_6 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (cost_cells: (@list (@list (@option Z)))) (zero_rows: (@list (@list Z))) (b: Z)  `(Inhabited (@list Z)) (PreH1 : (n = ((@Zlength Z) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (@list Z)) (zero_rows)) = b)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < b)) -> (((((@Zlength Z) ((Znth row zero_rows inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows inhabitant) 0) = 0)))) (PreH10 : (ZeroCostPrefix cost_cells b )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n input_values )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 zero_rows )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |->_)
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (cost_cells: (@list (@list (@option Z)))) (zero_rows: (@list (@list Z))) (b: Z)  `(Inhabited (@list Z)) (PreH1 : (n = ((@Zlength Z) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (@list Z)) (zero_rows)) = b)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < b)) -> (((((@Zlength Z) ((Znth row zero_rows inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows inhabitant) 0) = 0)))) (PreH10 : (ZeroCostPrefix cost_cells b )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n input_values )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 zero_rows )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |->_)
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (cost_cells: (@list (@list (@option Z)))) (zero_rows: (@list (@list Z))) (b: Z)  `(Inhabited (@list Z)) (PreH1 : (n = ((@Zlength Z) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (@list Z)) (zero_rows)) = b)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < b)) -> (((((@Zlength Z) ((Znth row zero_rows inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows inhabitant) 0) = 0)))) (PreH10 : (ZeroCostPrefix cost_cells b )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n input_values )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 zero_rows )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |->_)
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_9 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (cost_cells: (@list (@list (@option Z)))) (zero_rows: (@list (@list Z))) (b: Z)  `(Inhabited (@list Z)) (PreH1 : (n = ((@Zlength Z) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (@list Z)) (zero_rows)) = b)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < b)) -> (((((@Zlength Z) ((Znth row zero_rows inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows inhabitant) 0) = 0)))) (PreH10 : (ZeroCostPrefix cost_cells b )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n input_values )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 zero_rows )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |->_)
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (cost_cells: (@list (@list (@option Z)))) (zero_rows: (@list (@list Z))) (b: Z)  `(Inhabited (@list Z)) (PreH1 : (n = ((@Zlength Z) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (@list Z)) (zero_rows)) = b)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < b)) -> (((((@Zlength Z) ((Znth row zero_rows inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows inhabitant) 0) = 0)))) (PreH10 : (ZeroCostPrefix cost_cells b )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n input_values )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 zero_rows )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((b + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (cost_cells: (@list (@list (@option Z)))) (zero_rows: (@list (@list Z))) (b: Z)  `(Inhabited (@list Z)) (PreH1 : (n = ((@Zlength Z) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (@list Z)) (zero_rows)) = b)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < b)) -> (((((@Zlength Z) ((Znth row zero_rows inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows inhabitant) 0) = 0)))) (PreH10 : (ZeroCostPrefix cost_cells b )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n input_values )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 zero_rows )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (zero_costs: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (n = ((@Zlength Z) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values)))) (PreH5 : (((@Zlength (@list Z)) (zero_costs)) = 30)) (PreH6 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b zero_costs inhabitant) 0) = 0)))) (PreH7 : (CostBound zero_costs 0 )) (PreH8 : (((30 * n ) * n ) <= INT64_MAX)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p ((@Zlength Z) (input_values)) input_values )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (input_values)) tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 zero_costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_13 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (zero_costs: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (n = ((@Zlength Z) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values)))) (PreH5 : (((@Zlength (@list Z)) (zero_costs)) = 30)) (PreH6 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b zero_costs inhabitant) 0) = 0)))) (PreH7 : (CostBound zero_costs 0 )) (PreH8 : (((30 * n ) * n ) <= INT64_MAX)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p ((@Zlength Z) (input_values)) input_values )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (input_values)) tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 zero_costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (29 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 29) ”
.

Definition solver_safety_wit_14 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (zero_costs: (@list (@list Z))) (after: (@list Z)) (scratch_after: (@list (@option Z))) (cost_after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (SolveEffect input_values after zero_costs cost_after 0 n 29 )) (PreH2 : (CostBound cost_after (0 + (((29 + 1 ) * (n - 0 ) ) * (n - 0 ) ) ) )) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i after 0)) /\ ((Znth i after 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values)))) (PreH8 : (((@Zlength (@list Z)) (zero_costs)) = 30)) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b zero_costs inhabitant) 0) = 0)))) (PreH10 : (CostBound zero_costs 0 )) (PreH11 : (((30 * n ) * n ) <= INT64_MAX)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))),
  ((( &( "inv" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (input_values)) after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (input_values)) scratch_after )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_after )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  (IntArray.full input n input_values )
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_15 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (zero_costs: (@list (@list Z))) (after: (@list Z)) (scratch_after: (@list (@option Z))) (cost_after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (SolveEffect input_values after zero_costs cost_after 0 n 29 )) (PreH2 : (CostBound cost_after (0 + (((29 + 1 ) * (n - 0 ) ) * (n - 0 ) ) ) )) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i after 0)) /\ ((Znth i after 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values)))) (PreH8 : (((@Zlength (@list Z)) (zero_costs)) = 30)) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b zero_costs inhabitant) 0) = 0)))) (PreH10 : (CostBound zero_costs 0 )) (PreH11 : (((30 * n ) * n ) <= INT64_MAX)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))),
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "inv" ) )) # Int64  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (input_values)) after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (input_values)) scratch_after )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_after )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  (IntArray.full input n input_values )
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_16 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (zero_costs: (@list (@list Z))) (after: (@list Z)) (scratch_after: (@list (@option Z))) (cost_after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (SolveEffect input_values after zero_costs cost_after 0 n 29 )) (PreH2 : (CostBound cost_after (0 + (((29 + 1 ) * (n - 0 ) ) * (n - 0 ) ) ) )) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i after 0)) /\ ((Znth i after 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values)))) (PreH8 : (((@Zlength (@list Z)) (zero_costs)) = 30)) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b zero_costs inhabitant) 0) = 0)))) (PreH10 : (CostBound zero_costs 0 )) (PreH11 : (((30 * n ) * n ) <= INT64_MAX)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> 0)
  **  ((( &( "inv" ) )) # Int64  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (input_values)) after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (input_values)) scratch_after )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_after )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  (IntArray.full input n input_values )
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_17 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  (PreH1 : (n = ((@Zlength Z) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 30)) (PreH6 : (0 <= inv)) (PreH7 : (inv <= 90000000000)) (PreH8 : (0 <= x)) (PreH9 : (x < 1073741824)) (PreH10 : (((@Zlength Z) (current)) = n)) (PreH11 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH14 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> inv)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (30 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 30) ”
.

Definition solver_safety_wit_18 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (n = ((@Zlength Z) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (0 <= b)) (PreH5 : (b < 30)) (PreH6 : (0 <= inv)) (PreH7 : (inv <= 90000000000)) (PreH8 : (0 <= x)) (PreH9 : (x < 1073741824)) (PreH10 : (((@Zlength Z) (current)) = n)) (PreH11 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH14 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> inv)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (n = ((@Zlength Z) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (0 <= b)) (PreH5 : (b < 30)) (PreH6 : (0 <= inv)) (PreH7 : (inv <= 90000000000)) (PreH8 : (0 <= x)) (PreH9 : (x < 1073741824)) (PreH10 : (((@Zlength Z) (current)) = n)) (PreH11 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH14 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> inv)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_20 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> inv)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((inv + (Znth 1 (Znth b costs inhabitant) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (inv + (Znth 1 (Znth b costs inhabitant) 0) )) ”
) \/
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> inv)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((inv + (Znth 1 (Znth b costs inhabitant) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (inv + (Znth 1 (Znth b costs inhabitant) 0) )) ”
).

Definition solver_safety_wit_20_split_goal_1 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> inv)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((inv + (Znth 1 (Znth b costs inhabitant) 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_20_split_goal_2 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> inv)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((INT64_MIN) <= (inv + (Znth 1 (Znth b costs inhabitant) 0) )) ”
.

Definition solver_safety_wit_21 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> inv)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> (inv + (Znth 1 (Znth b costs inhabitant) 0) ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((Z.shiftl 1 b) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl 1 b)) ”
  &&  “ (0 <= 1) ”
  &&  “ (b <= 31) ”
  &&  “ (0 <= b) ”
) \/
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> (inv + (Znth 1 (Znth b costs inhabitant) 0) ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((Z.shiftl 1 b) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl 1 b)) ”
  &&  “ (0 <= 1) ”
  &&  “ (b <= 31) ”
  &&  “ (0 <= b) ”
).

Definition solver_safety_wit_22_split_goal_1 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> (inv + (Znth 1 (Znth b costs inhabitant) 0) ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((Z.shiftl 1 b) <= ((2^31) - 1 )) ”
.

Definition solver_safety_wit_22_split_goal_2 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> (inv + (Znth 1 (Znth b costs inhabitant) 0) ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((-(2^31)) <= (Z.shiftl 1 b)) ”
.

Definition solver_safety_wit_22_split_goal_3 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> (inv + (Znth 1 (Znth b costs inhabitant) 0) ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= 1) ”
.

Definition solver_safety_wit_22_split_goal_4 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> (inv + (Znth 1 (Znth b costs inhabitant) 0) ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (b <= 31) ”
.

Definition solver_safety_wit_22_split_goal_5 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> (inv + (Znth 1 (Znth b costs inhabitant) 0) ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= b) ”
.

Definition solver_safety_wit_23 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> (inv + (Znth 1 (Znth b costs inhabitant) 0) ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) >= (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> inv)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((inv + (Znth 0 (Znth b costs inhabitant) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (inv + (Znth 0 (Znth b costs inhabitant) 0) )) ”
) \/
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) >= (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> inv)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((inv + (Znth 0 (Znth b costs inhabitant) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (inv + (Znth 0 (Znth b costs inhabitant) 0) )) ”
).

Definition solver_safety_wit_24_split_goal_1 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) >= (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> inv)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((inv + (Znth 0 (Znth b costs inhabitant) 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_24_split_goal_2 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) >= (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> inv)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((INT64_MIN) <= (inv + (Znth 0 (Znth b costs inhabitant) 0) )) ”
.

Definition solver_safety_wit_25 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) >= (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> inv)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_26 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> (inv + (Znth 1 (Znth b costs inhabitant) 0) ))
  **  ((( &( "x" ) )) # Int  |-> (Z.lor x (Z.shiftl 1 b)))
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((b + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b + 1 )) ”
.

Definition solver_safety_wit_27 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> (inv + (Znth 1 (Znth b costs inhabitant) 0) ))
  **  ((( &( "x" ) )) # Int  |-> (Z.lor x (Z.shiftl 1 b)))
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_28 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) >= (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> (inv + (Znth 0 (Znth b costs inhabitant) 0) ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ ((b + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b + 1 )) ”
.

Definition solver_safety_wit_29 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) >= (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "inv" ) )) # Int64  |-> (inv + (Znth 0 (Znth b costs inhabitant) 0) ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_30 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (costs: (@list (@list Z))) (x: Z) (inv: Z)  (PreH1 : (0 <= n)) (PreH2 : (Spec input_values ((@pair Z Z) (inv) (x)) )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "inv" ) )) # Int64  |-> inv)
  **  (IntArray.full input n input_values )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |-> inv)
  **  ((out_x) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_31 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (tmp_p: Z) (costs: (@list (@list Z))) (x: Z) (inv: Z)  (PreH1 : (0 <= n)) (PreH2 : (Spec input_values ((@pair Z Z) (inv) (x)) )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "inv" ) )) # Int64  |-> inv)
  **  (IntArray.full input n input_values )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 costs )
  **  ((( &( "a" ) )) # Ptr  |-> 0)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |-> inv)
  **  ((out_x) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_entail_wit_1 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (retval: Z) (cells: (@list (@option Z))) (retval_2: Z) (cells_2: (@list (@option Z)))  (PreH1 : (retval_2 <> 0)) (PreH2 : (((@Zlength (@option Z)) (cells_2)) = n)) (PreH3 : (retval <> 0)) (PreH4 : (((@Zlength (@option Z)) (cells)) = n)) (PreH5 : (1 <= ((@Zlength Z) (input_values)))) (PreH6 : (((@Zlength Z) (input_values)) <= 300000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i input_values 0)) /\ ((Znth i input_values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (input_values)))),
  (IntArray.mixed_full retval_2 n cells_2 )
  **  (IntArray.mixed_full retval n cells )
  **  (IntArray.full input n input_values )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> retval)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_2)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  EX (a_p: Z)  (tmp_p: Z)  (a_cells: (@list (@option Z)))  (tmp_cells: (@list (@option Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength (@option Z)) (a_cells)) = n) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells)) = n) ”
  &&  “ (InputCopyPrefix input_values a_cells 0 ) ”
  &&  (IntArray.full input n input_values )
  **  (IntArray.mixed_full a_p n a_cells )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
) \/
(
forall (input_values: (@list Z)) (n: Z) (retval: Z) (cells: (@list (@option Z))) (retval_2: Z) (cells_2: (@list (@option Z)))  (PreH1 : (retval_2 <> 0)) (PreH2 : (((@Zlength (@option Z)) (cells_2)) = n)) (PreH3 : (retval <> 0)) (PreH4 : (((@Zlength (@option Z)) (cells)) = n)) (PreH5 : (1 <= ((@Zlength Z) (input_values)))) (PreH6 : (((@Zlength Z) (input_values)) <= 300000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i input_values 0)) /\ ((Znth i input_values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (input_values)))),
  TT && emp 
|--
  “ (InputCopyPrefix input_values cells 0 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (retval: Z) (cells: (@list (@option Z))) (retval_2: Z) (cells_2: (@list (@option Z)))  (PreH1 : (retval_2 <> 0)) (PreH2 : (((@Zlength (@option Z)) (cells_2)) = n)) (PreH3 : (retval <> 0)) (PreH4 : (((@Zlength (@option Z)) (cells)) = n)) (PreH5 : (1 <= ((@Zlength Z) (input_values)))) (PreH6 : (((@Zlength Z) (input_values)) <= 300000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i input_values 0)) /\ ((Znth i input_values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (input_values)))),
  (InputCopyPrefix input_values cells 0 )
.

Definition solver_entail_wit_2 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (a_cells: (@list (@option Z))) (tmp_cells: (@list (@option Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (@option Z)) (a_cells)) = n)) (PreH9 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i )),
  (IntArray.mixed_full a_p n ((@replace_Znth (@option Z)) (i) (((@Some Z) ((Znth i input_values 0)))) (a_cells)) )
  **  (IntArray.full input n input_values )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  EX (a_p_2: Z)  (tmp_p_2: Z)  (a_cells_2: (@list (@option Z)))  (tmp_cells_2: (@list (@option Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength (@option Z)) (a_cells_2)) = n) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells_2)) = n) ”
  &&  “ (InputCopyPrefix input_values a_cells_2 (i + 1 ) ) ”
  &&  (IntArray.full input n input_values )
  **  (IntArray.mixed_full a_p_2 n a_cells_2 )
  **  (IntArray.mixed_full tmp_p_2 n tmp_cells_2 )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p_2)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p_2)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
) \/
(
forall (input_values: (@list Z)) (n: Z) (a_cells: (@list (@option Z))) (tmp_cells: (@list (@option Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (@option Z)) (a_cells)) = n)) (PreH9 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i )),
  TT && emp 
|--
  “ (InputCopyPrefix input_values ((@replace_Znth (@option Z)) (i) (((@Some Z) ((Znth i input_values 0)))) (a_cells)) (i + 1 ) ) ”
  &&  “ (((@Zlength (@option Z)) (((@replace_Znth (@option Z)) (i) (((@Some Z) ((Znth i input_values 0)))) (a_cells)))) = n) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (a_cells: (@list (@option Z))) (tmp_cells: (@list (@option Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (@option Z)) (a_cells)) = n)) (PreH9 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i )),
  (InputCopyPrefix input_values ((@replace_Znth (@option Z)) (i) (((@Some Z) ((Znth i input_values 0)))) (a_cells)) (i + 1 ) )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (input_values: (@list Z)) (n: Z) (a_cells: (@list (@option Z))) (tmp_cells: (@list (@option Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (@option Z)) (a_cells)) = n)) (PreH9 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i )),
  (((@Zlength (@option Z)) (((@replace_Znth (@option Z)) (i) (((@Some Z) ((Znth i input_values 0)))) (a_cells)))) = n)
.

Definition solver_entail_wit_3 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (a_cells: (@list (@option Z))) (tmp_cells: (@list (@option Z))) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (@option Z)) (a_cells)) = n)) (PreH9 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i )),
  (IntArray.full input n input_values )
  **  (IntArray.mixed_full a_p n a_cells )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  EX (a_p_2: Z)  (tmp_p_2: Z)  (tmp_cells_2: (@list (@option Z)))  (cost_cells: (@list (@list (@option Z))))  (zero_rows: (@list (@list Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 30) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells_2)) = n) ”
  &&  “ (((@Zlength (@list Z)) (zero_rows)) = 0) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 0)) -> (((((@Zlength Z) ((Znth row zero_rows inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows inhabitant) 0) = 0))) ”
  &&  “ (ZeroCostPrefix cost_cells 0 ) ”
  &&  (IntArray.full input n input_values )
  **  (IntArray.full a_p_2 n input_values )
  **  (IntArray.mixed_full tmp_p_2 n tmp_cells_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 0 2 zero_rows )
  **  (Int64Array2.undef_full (( &( "cost" ) ) + (0 * (2 * sizeof(INT64)))) (30 - 0 ) 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p_2)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p_2)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
) \/
(
forall (input_values: (@list Z)) (n: Z) (a_p: Z) (a_cells: (@list (@option Z))) (tmp_cells: (@list (@option Z))) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (@option Z)) (a_cells)) = n)) (PreH9 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i )),
  (IntArray.mixed_full a_p n a_cells )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
|--
  EX (cost_cells: (@list (@list (@option Z))))  (zero_rows: (@list (@list Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 30) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells)) = n) ”
  &&  “ (((@Zlength (@list Z)) (zero_rows)) = 0) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 0)) -> (((((@Zlength Z) ((Znth row zero_rows inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows inhabitant) 0) = 0))) ”
  &&  “ (ZeroCostPrefix cost_cells 0 ) ”
  &&  (IntArray.full a_p n input_values )
  **  (Int64Array2.full ( &( "cost" ) ) 0 2 zero_rows )
  **  (Int64Array2.undef_full (( &( "cost" ) ) + (0 * (2 * sizeof(INT64)))) (30 - 0 ) 2 )
).

Definition solver_entail_wit_4 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (cost_cells: (@list (@list (@option Z)))) (zero_rows: (@list (@list Z))) (b: Z)  `(Inhabited (@list Z)) (PreH1 : (b < 30)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH6 : (0 <= b)) (PreH7 : (b <= 30)) (PreH8 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH9 : (((@Zlength (@list Z)) (zero_rows)) = b)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < b)) -> (((((@Zlength Z) ((Znth row zero_rows inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows inhabitant) 0) = 0)))) (PreH11 : (ZeroCostPrefix cost_cells b )),
  (IntArray.full input n input_values )
  **  (IntArray.full a_p n input_values )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 zero_rows )
  **  (Int64Array2.undef_full (( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) (30 - b ) 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  EX (a_p_2: Z)  (tmp_p_2: Z)  (tmp_cells_2: (@list (@option Z)))  (cost_cells_2: (@list (@list (@option Z))))  (zero_rows_2: (@list (@list Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ (0 <= b) ”
  &&  “ (b < 30) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells_2)) = n) ”
  &&  “ (((@Zlength (@list Z)) (zero_rows_2)) = b) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < b)) -> (((((@Zlength Z) ((Znth row zero_rows_2 inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows_2 inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows_2 inhabitant) 0) = 0))) ”
  &&  “ (ZeroCostPrefix cost_cells_2 b ) ”
  &&  (IntArray.full input n input_values )
  **  (IntArray.full a_p_2 n input_values )
  **  (IntArray.mixed_full tmp_p_2 n tmp_cells_2 )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 zero_rows_2 )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |->_)
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p_2)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p_2)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
) \/
(
forall (input_values: (@list Z)) (n: Z) (tmp_cells: (@list (@option Z))) (cost_cells: (@list (@list (@option Z)))) (zero_rows: (@list (@list Z))) (b: Z)  `(Inhabited (@list Z)) (PreH1 : (b < 30)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH6 : (0 <= b)) (PreH7 : (b <= 30)) (PreH8 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH9 : (((@Zlength (@list Z)) (zero_rows)) = b)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < b)) -> (((((@Zlength Z) ((Znth row zero_rows inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows inhabitant) 0) = 0)))) (PreH11 : (ZeroCostPrefix cost_cells b )),
  (Int64Array2.full ( &( "cost" ) ) b 2 zero_rows )
  **  (Int64Array2.undef_full (( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) (30 - b ) 2 )
|--
  EX (cost_cells_2: (@list (@list (@option Z))))  (zero_rows_2: (@list (@list Z)))  (x: Z)  (x_2: Z) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ (0 <= b) ”
  &&  “ (b < 30) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells)) = n) ”
  &&  “ (((@Zlength (@list Z)) (zero_rows_2)) = b) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < b)) -> (((((@Zlength Z) ((Znth row zero_rows_2 inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows_2 inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows_2 inhabitant) 0) = 0))) ”
  &&  “ (ZeroCostPrefix cost_cells_2 b ) ”
  &&  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> x_2)
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> x)
  **  (Int64Array2.full ( &( "cost" ) ) b 2 zero_rows_2 )
  **  (Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 )
).

Definition solver_entail_wit_5 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (cost_cells: (@list (@list (@option Z)))) (zero_rows: (@list (@list Z))) (b: Z)  `(Inhabited (@list Z)) (PreH1 : (n = ((@Zlength Z) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (@list Z)) (zero_rows)) = b)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < b)) -> (((((@Zlength Z) ((Znth row zero_rows inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows inhabitant) 0) = 0)))) (PreH10 : (ZeroCostPrefix cost_cells b )),
  (IntArray.full input n input_values )
  **  (IntArray.full a_p n input_values )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 zero_rows )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  EX (a_p_2: Z)  (tmp_p_2: Z)  (tmp_cells_2: (@list (@option Z)))  (cost_cells_2: (@list (@list (@option Z))))  (zero_rows_2: (@list (@list Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ (0 <= (b + 1 )) ”
  &&  “ ((b + 1 ) <= 30) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells_2)) = n) ”
  &&  “ (((@Zlength (@list Z)) (zero_rows_2)) = (b + 1 )) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < (b + 1 ))) -> (((((@Zlength Z) ((Znth row zero_rows_2 inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows_2 inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows_2 inhabitant) 0) = 0))) ”
  &&  “ (ZeroCostPrefix cost_cells_2 (b + 1 ) ) ”
  &&  (IntArray.full input n input_values )
  **  (IntArray.full a_p_2 n input_values )
  **  (IntArray.mixed_full tmp_p_2 n tmp_cells_2 )
  **  (Int64Array2.full ( &( "cost" ) ) (b + 1 ) 2 zero_rows_2 )
  **  (Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) (30 - (b + 1 ) ) 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p_2)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p_2)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
) \/
(
forall (input_values: (@list Z)) (n: Z) (tmp_cells: (@list (@option Z))) (cost_cells: (@list (@list (@option Z)))) (zero_rows: (@list (@list Z))) (b: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= INT64_MAX)) (PreH2 : (0 >= INT64_MIN)) (PreH3 : (n = ((@Zlength Z) (input_values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH7 : (0 <= b)) (PreH8 : (b < 30)) (PreH9 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH10 : (((@Zlength (@list Z)) (zero_rows)) = b)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < b)) -> (((((@Zlength Z) ((Znth row zero_rows inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows inhabitant) 0) = 0)))) (PreH12 : (ZeroCostPrefix cost_cells b )),
  (Int64Array2.full ( &( "cost" ) ) b 2 zero_rows )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 )
|--
  EX (cost_cells_2: (@list (@list (@option Z))))  (zero_rows_2: (@list (@list Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ (0 <= (b + 1 )) ”
  &&  “ ((b + 1 ) <= 30) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells)) = n) ”
  &&  “ (((@Zlength (@list Z)) (zero_rows_2)) = (b + 1 )) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < (b + 1 ))) -> (((((@Zlength Z) ((Znth row zero_rows_2 inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows_2 inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows_2 inhabitant) 0) = 0))) ”
  &&  “ (ZeroCostPrefix cost_cells_2 (b + 1 ) ) ”
  &&  (Int64Array2.full ( &( "cost" ) ) (b + 1 ) 2 zero_rows_2 )
  **  (Int64Array2.undef_full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) (30 - (b + 1 ) ) 2 )
).

Definition solver_entail_wit_6 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (cost_cells: (@list (@list (@option Z)))) (zero_rows: (@list (@list Z))) (b: Z)  `(Inhabited (@list Z)) (PreH1 : (b >= 30)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH6 : (0 <= b)) (PreH7 : (b <= 30)) (PreH8 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH9 : (((@Zlength (@list Z)) (zero_rows)) = b)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < b)) -> (((((@Zlength Z) ((Znth row zero_rows inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows inhabitant) 0) = 0)))) (PreH11 : (ZeroCostPrefix cost_cells b )),
  (IntArray.full input n input_values )
  **  (IntArray.full a_p n input_values )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 zero_rows )
  **  (Int64Array2.undef_full (( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) (30 - b ) 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  EX (a_p_2: Z)  (tmp_p_2: Z)  (tmp_cells_2: (@list (@option Z)))  (zero_costs: (@list (@list Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells_2)) = ((@Zlength Z) (input_values))) ”
  &&  “ (((@Zlength (@list Z)) (zero_costs)) = 30) ”
  &&  “ forall (b_2 : Z), (((0 <= b_2) /\ (b_2 < 30)) -> (((((@Zlength Z) ((Znth b_2 zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b_2 zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b_2 zero_costs inhabitant) 0) = 0))) ”
  &&  “ (CostBound zero_costs 0 ) ”
  &&  “ (((30 * n ) * n ) <= INT64_MAX) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  (IntArray.full input n input_values )
  **  (IntArray.full a_p_2 ((@Zlength Z) (input_values)) input_values )
  **  (IntArray.mixed_full tmp_p_2 ((@Zlength Z) (input_values)) tmp_cells_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 zero_costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p_2)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p_2)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
) \/
(
forall (input_values: (@list Z)) (n: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (cost_cells: (@list (@list (@option Z)))) (zero_rows: (@list (@list Z))) (b: Z)  `(Inhabited (@list Z)) (PreH1 : (b >= 30)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH6 : (0 <= b)) (PreH7 : (b <= 30)) (PreH8 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH9 : (((@Zlength (@list Z)) (zero_rows)) = b)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < b)) -> (((((@Zlength Z) ((Znth row zero_rows inhabitant))) = 2) /\ ((Znth 0 (Znth row zero_rows inhabitant) 0) = 0)) /\ ((Znth 1 (Znth row zero_rows inhabitant) 0) = 0)))) (PreH11 : (ZeroCostPrefix cost_cells b )),
  (IntArray.full a_p n input_values )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 zero_rows )
  **  (Int64Array2.undef_full (( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) (30 - b ) 2 )
|--
  EX (tmp_cells_2: (@list (@option Z)))  (zero_costs: (@list (@list Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells_2)) = ((@Zlength Z) (input_values))) ”
  &&  “ (((@Zlength (@list Z)) (zero_costs)) = 30) ”
  &&  “ forall (b_2 : Z), (((0 <= b_2) /\ (b_2 < 30)) -> (((((@Zlength Z) ((Znth b_2 zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b_2 zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b_2 zero_costs inhabitant) 0) = 0))) ”
  &&  “ (CostBound zero_costs 0 ) ”
  &&  “ (((30 * n ) * n ) <= INT64_MAX) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  (IntArray.full a_p ((@Zlength Z) (input_values)) input_values )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (input_values)) tmp_cells_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 zero_costs )
).

Definition solver_entail_wit_7 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (zero_costs: (@list (@list Z))) (after: (@list Z)) (scratch_after: (@list (@option Z))) (cost_after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (SolveEffect input_values after zero_costs cost_after 0 n 29 )) (PreH2 : (CostBound cost_after (0 + (((29 + 1 ) * (n - 0 ) ) * (n - 0 ) ) ) )) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i after 0)) /\ ((Znth i after 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values)))) (PreH8 : (((@Zlength (@list Z)) (zero_costs)) = 30)) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b zero_costs inhabitant) 0) = 0)))) (PreH10 : (CostBound zero_costs 0 )) (PreH11 : (((30 * n ) * n ) <= INT64_MAX)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (input_values)) after )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (input_values)) scratch_after )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_after )
  **  (IntArray.full input n input_values )
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  EX (a_p_2: Z)  (tmp_p_2: Z)  (current: (@list Z))  (tmp_cells_2: (@list (@option Z)))  (costs: (@list (@list Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 30) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 90000000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 1073741824) ”
  &&  “ (((@Zlength Z) (current)) = n) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000))) ”
  &&  “ (XorChoicePrefix input_values costs 0 0 0 ) ”
  &&  (IntArray.full input n input_values )
  **  (IntArray.full a_p_2 n current )
  **  (IntArray.mixed_full tmp_p_2 n tmp_cells_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p_2)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p_2)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
) \/
(
forall (input_values: (@list Z)) (n: Z) (tmp_cells: (@list (@option Z))) (zero_costs: (@list (@list Z))) (after: (@list Z)) (scratch_after: (@list (@option Z))) (cost_after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (SolveEffect input_values after zero_costs cost_after 0 n 29 )) (PreH2 : (CostBound cost_after (0 + (((29 + 1 ) * (n - 0 ) ) * (n - 0 ) ) ) )) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i after 0)) /\ ((Znth i after 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values)))) (PreH8 : (((@Zlength (@list Z)) (zero_costs)) = 30)) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b zero_costs inhabitant) 0) = 0)))) (PreH10 : (CostBound zero_costs 0 )) (PreH11 : (((30 * n ) * n ) <= INT64_MAX)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))),
  TT && emp 
|--
  “ (XorChoicePrefix input_values cost_after 0 0 0 ) ”
  &&  “ (((@Zlength (@option Z)) (scratch_after)) = n) ”
  &&  “ (((@Zlength Z) (after)) = n) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (tmp_cells: (@list (@option Z))) (zero_costs: (@list (@list Z))) (after: (@list Z)) (cost_after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (SolveEffect input_values after zero_costs cost_after 0 n 29 )) (PreH2 : (CostBound cost_after (0 + (((29 + 1 ) * (n - 0 ) ) * (n - 0 ) ) ) )) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i after 0)) /\ ((Znth i after 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values)))) (PreH8 : (((@Zlength (@list Z)) (zero_costs)) = 30)) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b zero_costs inhabitant) 0) = 0)))) (PreH10 : (CostBound zero_costs 0 )) (PreH11 : (((30 * n ) * n ) <= INT64_MAX)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))),
  (XorChoicePrefix input_values cost_after 0 0 0 )
.

Definition solver_entail_wit_7_split_goal_2 :=
forall (input_values: (@list Z)) (n: Z) (tmp_cells: (@list (@option Z))) (zero_costs: (@list (@list Z))) (after: (@list Z)) (scratch_after: (@list (@option Z))) (cost_after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (SolveEffect input_values after zero_costs cost_after 0 n 29 )) (PreH2 : (CostBound cost_after (0 + (((29 + 1 ) * (n - 0 ) ) * (n - 0 ) ) ) )) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i after 0)) /\ ((Znth i after 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values)))) (PreH8 : (((@Zlength (@list Z)) (zero_costs)) = 30)) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b zero_costs inhabitant) 0) = 0)))) (PreH10 : (CostBound zero_costs 0 )) (PreH11 : (((30 * n ) * n ) <= INT64_MAX)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))),
  (((@Zlength (@option Z)) (scratch_after)) = n)
.

Definition solver_entail_wit_7_split_goal_3 :=
forall (input_values: (@list Z)) (n: Z) (tmp_cells: (@list (@option Z))) (zero_costs: (@list (@list Z))) (after: (@list Z)) (cost_after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (SolveEffect input_values after zero_costs cost_after 0 n 29 )) (PreH2 : (CostBound cost_after (0 + (((29 + 1 ) * (n - 0 ) ) * (n - 0 ) ) ) )) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i after 0)) /\ ((Znth i after 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values)))) (PreH8 : (((@Zlength (@list Z)) (zero_costs)) = 30)) (PreH9 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b zero_costs inhabitant) 0) = 0)))) (PreH10 : (CostBound zero_costs 0 )) (PreH11 : (((30 * n ) * n ) <= INT64_MAX)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))),
  (((@Zlength Z) (after)) = n)
.

Definition solver_entail_wit_8 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (b < 30)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  EX (a_p_2: Z)  (tmp_p_2: Z)  (current_2: (@list Z))  (tmp_cells_2: (@list (@option Z)))  (costs_2: (@list (@list Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (0 <= b) ”
  &&  “ (b < 30) ”
  &&  “ (0 <= inv) ”
  &&  “ (inv <= 90000000000) ”
  &&  “ (0 <= x) ”
  &&  “ (x < 1073741824) ”
  &&  “ (((@Zlength Z) (current_2)) = n) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current_2 0)) /\ ((Znth k current_2 0) <= 1000000000))) ”
  &&  “ (XorChoicePrefix input_values costs_2 b inv x ) ”
  &&  (IntArray.full input n input_values )
  **  (IntArray.full a_p_2 n current_2 )
  **  (IntArray.mixed_full tmp_p_2 n tmp_cells_2 )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs_2)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs_2 inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs_2 inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs_2)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p_2)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p_2)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
) \/
(
forall (input_values: (@list Z)) (n: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (b < 30)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  (Int64Array2.full ( &( "cost" ) ) 30 2 costs )
|--
  EX (costs_2: (@list (@list Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (0 <= b) ”
  &&  “ (b < 30) ”
  &&  “ (0 <= inv) ”
  &&  “ (inv <= 90000000000) ”
  &&  “ (0 <= x) ”
  &&  “ (x < 1073741824) ”
  &&  “ (((@Zlength Z) (current)) = n) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000))) ”
  &&  “ (XorChoicePrefix input_values costs_2 b inv x ) ”
  &&  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs_2)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs_2 inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs_2 inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs_2)) )
).

Definition solver_entail_wit_9_1 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  EX (a_p_2: Z)  (tmp_p_2: Z)  (current_2: (@list Z))  (tmp_cells_2: (@list (@option Z)))  (costs_2: (@list (@list Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (0 <= (b + 1 )) ”
  &&  “ ((b + 1 ) <= 30) ”
  &&  “ (0 <= (inv + (Znth 1 (Znth b costs inhabitant) 0) )) ”
  &&  “ ((inv + (Znth 1 (Znth b costs inhabitant) 0) ) <= 90000000000) ”
  &&  “ (0 <= (Z.lor x (Z.shiftl 1 b))) ”
  &&  “ ((Z.lor x (Z.shiftl 1 b)) < 1073741824) ”
  &&  “ (((@Zlength Z) (current_2)) = n) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current_2 0)) /\ ((Znth k current_2 0) <= 1000000000))) ”
  &&  “ (XorChoicePrefix input_values costs_2 (b + 1 ) (inv + (Znth 1 (Znth b costs inhabitant) 0) ) (Z.lor x (Z.shiftl 1 b)) ) ”
  &&  (IntArray.full input n input_values )
  **  (IntArray.full a_p_2 n current_2 )
  **  (IntArray.mixed_full tmp_p_2 n tmp_cells_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 costs_2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p_2)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p_2)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
) \/
(
forall (input_values: (@list Z)) (n: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) <= INT64_MAX)) (PreH2 : ((Znth 0 (Znth b costs inhabitant) 0) <= INT64_MAX)) (PreH3 : ((Znth 1 (Znth b costs inhabitant) 0) >= INT64_MIN)) (PreH4 : ((Znth 0 (Znth b costs inhabitant) 0) >= INT64_MIN)) (PreH5 : ((Znth 1 (Znth b costs inhabitant) 0) < (Znth 0 (Znth b costs inhabitant) 0))) (PreH6 : (n = ((@Zlength Z) (input_values)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 300000)) (PreH9 : (0 <= b)) (PreH10 : (b < 30)) (PreH11 : (0 <= inv)) (PreH12 : (inv <= 90000000000)) (PreH13 : (0 <= x)) (PreH14 : (x < 1073741824)) (PreH15 : (((@Zlength Z) (current)) = n)) (PreH16 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH19 : (XorChoicePrefix input_values costs b inv x )),
  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
|--
  EX (costs_2: (@list (@list Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (0 <= (b + 1 )) ”
  &&  “ ((b + 1 ) <= 30) ”
  &&  “ (0 <= (inv + (Znth 1 (Znth b costs inhabitant) 0) )) ”
  &&  “ ((inv + (Znth 1 (Znth b costs inhabitant) 0) ) <= 90000000000) ”
  &&  “ (0 <= (Z.lor x (Z.shiftl 1 b))) ”
  &&  “ ((Z.lor x (Z.shiftl 1 b)) < 1073741824) ”
  &&  “ (((@Zlength Z) (current)) = n) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000))) ”
  &&  “ (XorChoicePrefix input_values costs_2 (b + 1 ) (inv + (Znth 1 (Znth b costs inhabitant) 0) ) (Z.lor x (Z.shiftl 1 b)) ) ”
  &&  (Int64Array2.full ( &( "cost" ) ) 30 2 costs_2 )
).

Definition solver_entail_wit_9_2 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) >= (Znth 0 (Znth b costs inhabitant) 0))) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b < 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  EX (a_p_2: Z)  (tmp_p_2: Z)  (current_2: (@list Z))  (tmp_cells_2: (@list (@option Z)))  (costs_2: (@list (@list Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (0 <= (b + 1 )) ”
  &&  “ ((b + 1 ) <= 30) ”
  &&  “ (0 <= (inv + (Znth 0 (Znth b costs inhabitant) 0) )) ”
  &&  “ ((inv + (Znth 0 (Znth b costs inhabitant) 0) ) <= 90000000000) ”
  &&  “ (0 <= x) ”
  &&  “ (x < 1073741824) ”
  &&  “ (((@Zlength Z) (current_2)) = n) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current_2 0)) /\ ((Znth k current_2 0) <= 1000000000))) ”
  &&  “ (XorChoicePrefix input_values costs_2 (b + 1 ) (inv + (Znth 0 (Znth b costs inhabitant) 0) ) x ) ”
  &&  (IntArray.full input n input_values )
  **  (IntArray.full a_p_2 n current_2 )
  **  (IntArray.mixed_full tmp_p_2 n tmp_cells_2 )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 costs_2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p_2)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p_2)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
) \/
(
forall (input_values: (@list Z)) (n: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 1 (Znth b costs inhabitant) 0) <= INT64_MAX)) (PreH2 : ((Znth 0 (Znth b costs inhabitant) 0) <= INT64_MAX)) (PreH3 : ((Znth 1 (Znth b costs inhabitant) 0) >= INT64_MIN)) (PreH4 : ((Znth 0 (Znth b costs inhabitant) 0) >= INT64_MIN)) (PreH5 : ((Znth 1 (Znth b costs inhabitant) 0) >= (Znth 0 (Znth b costs inhabitant) 0))) (PreH6 : (n = ((@Zlength Z) (input_values)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 300000)) (PreH9 : (0 <= b)) (PreH10 : (b < 30)) (PreH11 : (0 <= inv)) (PreH12 : (inv <= 90000000000)) (PreH13 : (0 <= x)) (PreH14 : (x < 1073741824)) (PreH15 : (((@Zlength Z) (current)) = n)) (PreH16 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH19 : (XorChoicePrefix input_values costs b inv x )),
  (Int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (@list Z)) (0) (b) (costs)) )
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 (Znth b costs inhabitant) 0))
  **  ((((( &( "cost" ) ) + (b * (2 * sizeof(INT64)))) + (1 * sizeof(INT64)))) # Int64  |-> (Znth 1 (Znth b costs inhabitant) 0))
  **  (Int64Array2.full (( &( "cost" ) ) + ((b + 1 ) * (2 * sizeof(INT64)))) ((30 - b ) - 1 ) 2 ((@sublist (@list Z)) ((b + 1 )) (30) (costs)) )
|--
  EX (costs_2: (@list (@list Z))) ,
  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (0 <= (b + 1 )) ”
  &&  “ ((b + 1 ) <= 30) ”
  &&  “ (0 <= (inv + (Znth 0 (Znth b costs inhabitant) 0) )) ”
  &&  “ ((inv + (Znth 0 (Znth b costs inhabitant) 0) ) <= 90000000000) ”
  &&  “ (0 <= x) ”
  &&  “ (x < 1073741824) ”
  &&  “ (((@Zlength Z) (current)) = n) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000))) ”
  &&  “ (XorChoicePrefix input_values costs_2 (b + 1 ) (inv + (Znth 0 (Znth b costs inhabitant) 0) ) x ) ”
  &&  (Int64Array2.full ( &( "cost" ) ) 30 2 costs_2 )
).

Definition solver_entail_wit_10 :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  (PreH1 : (b >= 30)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  (IntArray.full input n input_values )
  **  (IntArray.full a_p n current )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |-> inv)
  **  ((out_x) # Int  |-> x)
|--
  EX (a_p_2: Z)  (tmp_p_2: Z)  (costs_2: (@list (@list Z))) ,
  “ (0 <= n) ”
  &&  “ (Spec input_values ((@pair Z Z) (inv) (x)) ) ”
  &&  (IntArray.full input n input_values )
  **  (IntArray.undef_full a_p_2 n )
  **  (IntArray.undef_full tmp_p_2 n )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 costs_2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p_2)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p_2)
  **  ((out_inv) # Int64  |-> inv)
  **  ((out_x) # Int  |-> x)
) \/
(
forall (input_values: (@list Z)) (n: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  (PreH1 : (b >= 30)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  TT && emp 
|--
  “ (Spec input_values ((@pair Z Z) (inv) (x)) ) ”
  &&  emp
).

Definition solver_entail_wit_10_split_goal_1 :=
forall (input_values: (@list Z)) (n: Z) (current: (@list Z)) (tmp_cells: (@list (@option Z))) (costs: (@list (@list Z))) (b: Z) (inv: Z) (x: Z)  (PreH1 : (b >= 30)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 30)) (PreH7 : (0 <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : (0 <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Z) (current)) = n)) (PreH12 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k current 0)) /\ ((Znth k current 0) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x )),
  (Spec input_values ((@pair Z Z) (inv) (x)) )
.

Definition solver_return_wit_1 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (costs: (@list (@list Z))) (x: Z) (inv: Z)  (PreH1 : (0 <= n)) (PreH2 : (Spec input_values ((@pair Z Z) (inv) (x)) )),
  (IntArray.full input n input_values )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 costs )
  **  ((( &( "a" ) )) # Ptr  |-> 0)
  **  ((( &( "tmp" ) )) # Ptr  |-> 0)
  **  ((out_inv) # Int64  |-> inv)
  **  ((out_x) # Int  |-> x)
|--
  EX (inv_2: Z)  (x_2: Z)  (cost_post: (@list (@list Z))) ,
  “ (Spec input_values ((@pair Z Z) (inv_2) (x_2)) ) ”
  &&  (IntArray.full input n input_values )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 cost_post )
  **  ((( &( "a" ) )) # Ptr  |-> 0)
  **  ((( &( "tmp" ) )) # Ptr  |-> 0)
  **  ((out_inv) # Int64  |-> inv_2)
  **  ((out_x) # Int  |-> x_2)
.

Definition solver_partial_solve_wit_1 :=
forall (input_values: (@list Z)) (a_before: Z) (tmp_before: Z) (input: Z) (n: Z) (out_inv: Z) (out_x: Z)  (PreH1 : (1 <= ((@Zlength Z) (input_values)))) (PreH2 : (((@Zlength Z) (input_values)) <= 300000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i input_values 0)) /\ ((Znth i input_values 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (input_values)))),
  (IntArray.full input n input_values )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_before)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_before)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= n) ”
  &&  “ ((n * sizeof(INT) ) = (n * sizeof(INT) )) ”
  &&  “ (1 <= ((@Zlength Z) (input_values))) ”
  &&  “ (((@Zlength Z) (input_values)) <= 300000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i input_values 0)) /\ ((Znth i input_values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (input_values))) ”
  &&  (IntArray.full input n input_values )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_before)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_before)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
.

Definition solver_partial_solve_wit_2 :=
forall (input_values: (@list Z)) (tmp_before: Z) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (retval: Z) (cells: (@list (@option Z)))  (PreH1 : (retval <> 0)) (PreH2 : (((@Zlength (@option Z)) (cells)) = n)) (PreH3 : (1 <= ((@Zlength Z) (input_values)))) (PreH4 : (((@Zlength Z) (input_values)) <= 300000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i input_values 0)) /\ ((Znth i input_values 0) <= 1000000000)))) (PreH6 : (n = ((@Zlength Z) (input_values)))),
  (IntArray.mixed_full retval n cells )
  **  (IntArray.full input n input_values )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> retval)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_before)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= n) ”
  &&  “ ((n * sizeof(INT) ) = (n * sizeof(INT) )) ”
  &&  “ (retval <> 0) ”
  &&  “ (((@Zlength (@option Z)) (cells)) = n) ”
  &&  “ (1 <= ((@Zlength Z) (input_values))) ”
  &&  “ (((@Zlength Z) (input_values)) <= 300000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i input_values 0)) /\ ((Znth i input_values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (input_values))) ”
  &&  (IntArray.mixed_full retval n cells )
  **  (IntArray.full input n input_values )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> retval)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_before)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
.

Definition solver_partial_solve_wit_3 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (a_cells: (@list (@option Z))) (tmp_cells: (@list (@option Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (@option Z)) (a_cells)) = n)) (PreH9 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i )),
  (IntArray.full input n input_values )
  **  (IntArray.mixed_full a_p n a_cells )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength (@option Z)) (a_cells)) = n) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells)) = n) ”
  &&  “ (InputCopyPrefix input_values a_cells i ) ”
  &&  (((input + (i * sizeof(INT)))) # Int  |-> (Znth i input_values 0))
  **  (IntArray.missing_i input i 0 n input_values )
  **  (IntArray.mixed_full a_p n a_cells )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
.

Definition solver_partial_solve_wit_4 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (a_cells: (@list (@option Z))) (tmp_cells: (@list (@option Z))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (@option Z)) (a_cells)) = n)) (PreH9 : (((@Zlength (@option Z)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i )),
  (IntArray.full input n input_values )
  **  (IntArray.mixed_full a_p n a_cells )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength (@option Z)) (a_cells)) = n) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells)) = n) ”
  &&  “ (InputCopyPrefix input_values a_cells i ) ”
  &&  (((a_p + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i a_p i 0 n a_cells )
  **  (IntArray.full input n input_values )
  **  (IntArray.mixed_full tmp_p n tmp_cells )
  **  (Int64Array2.undef_full ( &( "cost" ) ) 30 2 )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
.

Definition solver_partial_solve_wit_5_pure :=
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (zero_costs: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (n = ((@Zlength Z) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values)))) (PreH5 : (((@Zlength (@list Z)) (zero_costs)) = 30)) (PreH6 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b zero_costs inhabitant) 0) = 0)))) (PreH7 : (CostBound zero_costs 0 )) (PreH8 : (((30 * n ) * n ) <= INT64_MAX)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p ((@Zlength Z) (input_values)) input_values )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (input_values)) tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 zero_costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b zero_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b zero_costs inhabitant) 0)))) ”
) \/
(
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (zero_costs: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (n = ((@Zlength Z) (input_values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values)))) (PreH7 : (((@Zlength (@list Z)) (zero_costs)) = 30)) (PreH8 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b zero_costs inhabitant) 0) = 0)))) (PreH9 : (CostBound zero_costs 0 )) (PreH10 : (((30 * n ) * n ) <= INT64_MAX)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p ((@Zlength Z) (input_values)) input_values )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (input_values)) tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 zero_costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b zero_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b zero_costs inhabitant) 0)))) ”
).

Definition solver_partial_solve_wit_5_pure_split_goal_1 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (zero_costs: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (n = ((@Zlength Z) (input_values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values)))) (PreH7 : (((@Zlength (@list Z)) (zero_costs)) = 30)) (PreH8 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b zero_costs inhabitant) 0) = 0)))) (PreH9 : (CostBound zero_costs 0 )) (PreH10 : (((30 * n ) * n ) <= INT64_MAX)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_inv" ) )) # Ptr  |-> out_inv)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  (IntArray.full input n input_values )
  **  (IntArray.full a_p ((@Zlength Z) (input_values)) input_values )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (input_values)) tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 zero_costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b zero_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b zero_costs inhabitant) 0)))) ”
.

Definition solver_partial_solve_wit_5_aux :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (tmp_cells: (@list (@option Z))) (zero_costs: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (n = ((@Zlength Z) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values)))) (PreH5 : (((@Zlength (@list Z)) (zero_costs)) = 30)) (PreH6 : forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b zero_costs inhabitant) 0) = 0)))) (PreH7 : (CostBound zero_costs 0 )) (PreH8 : (((30 * n ) * n ) <= INT64_MAX)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000)))),
  (IntArray.full input n input_values )
  **  (IntArray.full a_p ((@Zlength Z) (input_values)) input_values )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (input_values)) tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 zero_costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= ((@Zlength Z) (input_values))) ”
  &&  “ (((@Zlength Z) (input_values)) <= 300000) ”
  &&  “ ((-1) <= 29) ”
  &&  “ (29 < 30) ”
  &&  “ (((@Zlength Z) (input_values)) = ((@Zlength Z) (input_values))) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values))) ”
  &&  “ (((@Zlength (@list Z)) (zero_costs)) = 30) ”
  &&  “ (0 <= 0) ”
  &&  “ ((0 + (((29 + 1 ) * (n - 0 ) ) * (n - 0 ) ) ) <= INT64_MAX) ”
  &&  “ (CostBound zero_costs 0 ) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ (0 <= (Znth 0 (Znth b zero_costs inhabitant) 0))) /\ (0 <= (Znth 1 (Znth b zero_costs inhabitant) 0)))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth i input_values 0)) /\ ((Znth i input_values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (input_values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (((@Zlength (@option Z)) (tmp_cells)) = ((@Zlength Z) (input_values))) ”
  &&  “ (((@Zlength (@list Z)) (zero_costs)) = 30) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < 30)) -> (((((@Zlength Z) ((Znth b zero_costs inhabitant))) = 2) /\ ((Znth 0 (Znth b zero_costs inhabitant) 0) = 0)) /\ ((Znth 1 (Znth b zero_costs inhabitant) 0) = 0))) ”
  &&  “ (CostBound zero_costs 0 ) ”
  &&  “ (((30 * n ) * n ) <= INT64_MAX) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (input_values)))) -> ((0 <= (Znth k input_values 0)) /\ ((Znth k input_values 0) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  (IntArray.full a_p ((@Zlength Z) (input_values)) input_values )
  **  (IntArray.mixed_full tmp_p ((@Zlength Z) (input_values)) tmp_cells )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 zero_costs )
  **  (IntArray.full input n input_values )
  **  ((out_inv) # Int64  |->_)
  **  ((out_x) # Int  |->_)
.

Definition solver_partial_solve_wit_5 := solver_partial_solve_wit_5_pure -> solver_partial_solve_wit_5_aux.

Definition solver_partial_solve_wit_6 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (costs: (@list (@list Z))) (x: Z) (inv: Z)  (PreH1 : (0 <= n)) (PreH2 : (Spec input_values ((@pair Z Z) (inv) (x)) )),
  (IntArray.full input n input_values )
  **  (IntArray.undef_full a_p n )
  **  (IntArray.undef_full tmp_p n )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |-> inv)
  **  ((out_x) # Int  |-> x)
|--
  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (Spec input_values ((@pair Z Z) (inv) (x)) ) ”
  &&  (IntArray.undef_full a_p n )
  **  (IntArray.full input n input_values )
  **  (IntArray.undef_full tmp_p n )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |-> inv)
  **  ((out_x) # Int  |-> x)
.

Definition solver_partial_solve_wit_7 :=
forall (input_values: (@list Z)) (input: Z) (n: Z) (out_inv: Z) (out_x: Z) (a_p: Z) (tmp_p: Z) (costs: (@list (@list Z))) (x: Z) (inv: Z)  (PreH1 : (0 <= n)) (PreH2 : (Spec input_values ((@pair Z Z) (inv) (x)) )),
  (IntArray.full input n input_values )
  **  (IntArray.undef_full tmp_p n )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |-> inv)
  **  ((out_x) # Int  |-> x)
|--
  “ (0 <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (Spec input_values ((@pair Z Z) (inv) (x)) ) ”
  &&  (IntArray.undef_full tmp_p n )
  **  (IntArray.full input n input_values )
  **  (Int64Array2.full ( &( "cost" ) ) 30 2 costs )
  **  ((( &( "a" ) )) # Ptr  |-> a_p)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_p)
  **  ((out_inv) # Int64  |-> inv)
  **  ((out_x) # Int  |-> x)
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
Axiom proof_of_solve_entail_wit_1 : solve_entail_wit_1.
Axiom proof_of_solve_entail_wit_2_1 : solve_entail_wit_2_1.
Axiom proof_of_solve_entail_wit_2_2 : solve_entail_wit_2_2.
Axiom proof_of_solve_entail_wit_3 : solve_entail_wit_3.
Axiom proof_of_solve_entail_wit_4_1 : solve_entail_wit_4_1.
Axiom proof_of_solve_entail_wit_4_2 : solve_entail_wit_4_2.
Axiom proof_of_solve_entail_wit_5 : solve_entail_wit_5.
Axiom proof_of_solve_entail_wit_6 : solve_entail_wit_6.
Axiom proof_of_solve_entail_wit_7_1 : solve_entail_wit_7_1.
Axiom proof_of_solve_entail_wit_7_2 : solve_entail_wit_7_2.
Axiom proof_of_solve_entail_wit_8 : solve_entail_wit_8.
Axiom proof_of_solve_entail_wit_9 : solve_entail_wit_9.
Axiom proof_of_solve_entail_wit_10 : solve_entail_wit_10.
Axiom proof_of_solve_entail_wit_11 : solve_entail_wit_11.
Axiom proof_of_solve_entail_wit_12 : solve_entail_wit_12.
Axiom proof_of_solve_return_wit_1 : solve_return_wit_1.
Axiom proof_of_solve_return_wit_2 : solve_return_wit_2.
Axiom proof_of_solve_return_wit_3 : solve_return_wit_3.
Axiom proof_of_solve_partial_solve_wit_1 : solve_partial_solve_wit_1.
Axiom proof_of_solve_partial_solve_wit_2 : solve_partial_solve_wit_2.
Axiom proof_of_solve_partial_solve_wit_3 : solve_partial_solve_wit_3.
Axiom proof_of_solve_partial_solve_wit_4 : solve_partial_solve_wit_4.
Axiom proof_of_solve_partial_solve_wit_5 : solve_partial_solve_wit_5.
Axiom proof_of_solve_partial_solve_wit_6 : solve_partial_solve_wit_6.
Axiom proof_of_solve_partial_solve_wit_7 : solve_partial_solve_wit_7.
Axiom proof_of_solve_partial_solve_wit_8 : solve_partial_solve_wit_8.
Axiom proof_of_solve_partial_solve_wit_9_pure : solve_partial_solve_wit_9_pure.
Axiom proof_of_solve_partial_solve_wit_9 : solve_partial_solve_wit_9.
Axiom proof_of_solve_partial_solve_wit_10_pure : solve_partial_solve_wit_10_pure.
Axiom proof_of_solve_partial_solve_wit_10 : solve_partial_solve_wit_10.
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1.
Axiom proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5_pure : solver_partial_solve_wit_5_pure.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.

End VC_Correct.
