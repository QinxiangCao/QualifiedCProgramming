From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i64; i32;  * i32], void)%ctype :=
  fun F =>
ALL (added_values: (@list Z)),
HoareFun ([ * i64; i32;  * i32], void)%ctype
  (fun '((_ as added), ((_ as n), (_ as out))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i added_values 0)) /\ ((Znth i added_values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (added_values))) ”
  &&  (Int64Array.full added n added_values )
  **  (IntArray.full_shape out n )))
  (fun '((_ as added), ((_ as n), (_ as out))) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ (Spec added_values result ) ”
  &&  (Int64Array.full added n added_values )
  **  (IntArray.full out n result )))
  F.
End solver.
Module next_parity.
Definition default : naive_C_Rules.Spec ([i32; i64], i32)%ctype :=
  fun F =>
HoareFun ([i32; i64], i32)%ctype
  (fun '((_ as par), (_ as a)) =>
  (“ (0 <= par) ”
  &&  “ (par <= 1) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  emp))
  (fun '((_ as par), (_ as a)) retval =>
  (“ (NextParity par a retval ) ”
  &&  emp))
  F.
End next_parity.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module next_parity.
Definition default : Assertion :=
  func_ptr_spec ( &( "next_parity" ) ) Specs.next_parity.default.
End next_parity.
End FnPtrSpec.

(*----- Function next_parity -----*)

Definition next_parity_safety_wit_1 :=
forall (par: Z) (a: Z)  (PreH1 : (0 <= par)) (PreH2 : (par <= 1)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)),
  ((( &( "par" ) )) # Int  |-> par)
  **  ((( &( "a" ) )) # Int64  |-> a)
|--
  “ ((par + (a - 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (par + (a - 1 ) )) ”
.

Definition next_parity_safety_wit_2 :=
forall (par: Z) (a: Z)  (PreH1 : (0 <= par)) (PreH2 : (par <= 1)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)),
  ((( &( "par" ) )) # Int  |-> par)
  **  ((( &( "a" ) )) # Int64  |-> a)
|--
  “ ((a - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (a - 1 )) ”
.

Definition next_parity_safety_wit_3 :=
forall (par: Z) (a: Z)  (PreH1 : (0 <= par)) (PreH2 : (par <= 1)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)),
  ((( &( "par" ) )) # Int  |-> par)
  **  ((( &( "a" ) )) # Int64  |-> a)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition next_parity_safety_wit_4 :=
forall (par: Z) (a: Z)  (PreH1 : (0 <= par)) (PreH2 : (par <= 1)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)),
  ((( &( "par" ) )) # Int  |-> par)
  **  ((( &( "a" ) )) # Int64  |-> a)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition next_parity_return_wit_1 :=
(
forall (par: Z) (a: Z)  (PreH1 : (0 <= par)) (PreH2 : (par <= 1)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)),
  TT && emp 
|--
  “ (NextParity par a (Z.land (par + (a - 1 ) ) 1) ) ”
  &&  emp
) \/
(
forall (par: Z) (a: Z)  (PreH1 : (0 <= par)) (PreH2 : (par <= 1)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)),
  TT && emp 
|--
  “ (NextParity par a (Z.land (par + (a - 1 ) ) 1) ) ”
  &&  emp
).

Definition next_parity_return_wit_1_split_goal_1 :=
forall (par: Z) (a: Z)  (PreH1 : (0 <= par)) (PreH2 : (par <= 1)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)),
  (NextParity par a (Z.land (par + (a - 1 ) ) 1) )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i added_values 0)) /\ ((Znth i added_values 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (added_values)))),
  ((( &( "par" ) )) # Int  |->_)
  **  ((( &( "added" ) )) # Ptr  |-> added)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.full added n added_values )
  **  (IntArray.full_shape out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i added_values 0)) /\ ((Znth i added_values 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (added_values)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "par" ) )) # Int  |-> 0)
  **  ((( &( "added" ) )) # Ptr  |-> added)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.full added n added_values )
  **  (IntArray.full_shape out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (NextParity par (Znth i added_values 0) retval )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (added_values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (Int64Array.full added n added_values )
  **  ((( &( "added" ) )) # Ptr  |-> added)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "par" ) )) # Int  |-> retval)
  **  (IntArray.full out i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (NextParity par (Znth i added_values 0) retval )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (added_values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (Int64Array.full added n added_values )
  **  ((( &( "added" ) )) # Ptr  |-> added)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "par" ) )) # Int  |-> retval)
  **  (IntArray.full out i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_5 :=
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (NextParity par (Znth i added_values 0) retval )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (added_values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (IntArray.full out (i + 1 ) ((@app Z) (written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg out (i + 1 ) n )
  **  (Int64Array.full added n added_values )
  **  ((( &( "added" ) )) # Ptr  |-> added)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "par" ) )) # Int  |-> retval)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (NextParity par (Znth i added_values 0) retval )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (added_values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (IntArray.full out (i + 1 ) ((@app Z) (written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg out (i + 1 ) n )
  **  (Int64Array.full added n added_values )
  **  ((( &( "added" ) )) # Ptr  |-> added)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "par" ) )) # Int  |-> retval)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (NextParity par (Znth i added_values 0) retval )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (added_values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (IntArray.full out (i + 1 ) ((@app Z) (written) (((@cons Z) (2) ((@nil Z))))) )
  **  (IntArray.undef_seg out (i + 1 ) n )
  **  (Int64Array.full added n added_values )
  **  ((( &( "added" ) )) # Ptr  |-> added)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "par" ) )) # Int  |-> retval)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (NextParity par (Znth i added_values 0) retval )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (added_values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (IntArray.full out (i + 1 ) ((@app Z) (written) (((@cons Z) (2) ((@nil Z))))) )
  **  (IntArray.undef_seg out (i + 1 ) n )
  **  (Int64Array.full added n added_values )
  **  ((( &( "added" ) )) # Ptr  |-> added)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "par" ) )) # Int  |-> retval)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i added_values 0)) /\ ((Znth i added_values 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (added_values)))),
  (Int64Array.full added n added_values )
  **  (IntArray.full_shape out n )
|--
  EX (written: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (added_values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (SpiderPrefixState ((@sublist Z) (0) (0) (added_values)) written 0 ) ”
  &&  (Int64Array.full added n added_values )
  **  (IntArray.full out 0 written )
  **  (IntArray.undef_seg out 0 n )
) \/
(
forall (added_values: (@list Z)) (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i added_values 0)) /\ ((Znth i added_values 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (added_values)))),
  (IntArray.full_shape out n )
|--
  “ (SpiderPrefixState ((@sublist Z) (0) (0) (added_values)) (@nil Z) 0 ) ”
  &&  (IntArray.undef_seg out 0 n )
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (added_values: (@list Z)) (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i added_values 0)) /\ ((Znth i added_values 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (added_values)))),
  (IntArray.full_shape out n )
|--
  “ (SpiderPrefixState ((@sublist Z) (0) (0) (added_values)) (@nil Z) 0 ) ”
.

Definition solver_entail_wit_1_split_goal_spatial :=
forall (added_values: (@list Z)) (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i added_values 0)) /\ ((Znth i added_values 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (added_values)))),
  (IntArray.full_shape out n )
|--
  (IntArray.undef_seg out 0 n )
.

Definition solver_entail_wit_2_1 :=
(
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (NextParity par (Znth i added_values 0) retval )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (added_values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (IntArray.full out (i + 1 ) ((@app Z) (written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg out (i + 1 ) n )
  **  (Int64Array.full added n added_values )
|--
  EX (written_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (added_values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (SpiderPrefixState ((@sublist Z) (0) ((i + 1 )) (added_values)) written_2 retval ) ”
  &&  (Int64Array.full added n added_values )
  **  (IntArray.full out (i + 1 ) written_2 )
  **  (IntArray.undef_seg out (i + 1 ) n )
) \/
(
forall (added_values: (@list Z)) (n: Z) (written: (@list Z)) (i: Z) (par: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (NextParity par (Znth i added_values 0) retval )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (added_values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  TT && emp 
|--
  “ (SpiderPrefixState ((@sublist Z) (0) ((i + 1 )) (added_values)) ((@app Z) (written) (((@cons Z) (1) ((@nil Z))))) retval ) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (added_values: (@list Z)) (n: Z) (written: (@list Z)) (i: Z) (par: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (NextParity par (Znth i added_values 0) retval )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (added_values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (SpiderPrefixState ((@sublist Z) (0) ((i + 1 )) (added_values)) ((@app Z) (written) (((@cons Z) (1) ((@nil Z))))) retval )
.

Definition solver_entail_wit_2_2 :=
(
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (NextParity par (Znth i added_values 0) retval )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (added_values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (IntArray.full out (i + 1 ) ((@app Z) (written) (((@cons Z) (2) ((@nil Z))))) )
  **  (IntArray.undef_seg out (i + 1 ) n )
  **  (Int64Array.full added n added_values )
|--
  EX (written_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (added_values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (SpiderPrefixState ((@sublist Z) (0) ((i + 1 )) (added_values)) written_2 retval ) ”
  &&  (Int64Array.full added n added_values )
  **  (IntArray.full out (i + 1 ) written_2 )
  **  (IntArray.undef_seg out (i + 1 ) n )
) \/
(
forall (added_values: (@list Z)) (n: Z) (written: (@list Z)) (i: Z) (par: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (NextParity par (Znth i added_values 0) retval )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (added_values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  TT && emp 
|--
  “ (SpiderPrefixState ((@sublist Z) (0) ((i + 1 )) (added_values)) ((@app Z) (written) (((@cons Z) (2) ((@nil Z))))) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (added_values: (@list Z)) (n: Z) (written: (@list Z)) (i: Z) (par: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (NextParity par (Znth i added_values 0) retval )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (added_values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (SpiderPrefixState ((@sublist Z) (0) ((i + 1 )) (added_values)) ((@app Z) (written) (((@cons Z) (2) ((@nil Z))))) 0 )
.

Definition solver_return_wit_1 :=
(
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (added_values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (Int64Array.full added n added_values )
  **  (IntArray.full out i written )
  **  (IntArray.undef_seg out i n )
|--
  EX (result: (@list Z)) ,
  “ (Spec added_values result ) ”
  &&  (Int64Array.full added n added_values )
  **  (IntArray.full out n result )
) \/
(
forall (added_values: (@list Z)) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (added_values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (IntArray.full out i written )
|--
  EX (result: (@list Z)) ,
  “ (Spec added_values result ) ”
  &&  (IntArray.full out n result )
).

Definition solver_partial_solve_wit_1 :=
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (added_values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (Int64Array.full added n added_values )
  **  (IntArray.full out i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (added_values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par ) ”
  &&  (((added + (i * sizeof(INT64)))) # Int64  |-> (Znth i added_values 0))
  **  (Int64Array.missing_i added i 0 n added_values )
  **  (IntArray.full out i written )
  **  (IntArray.undef_seg out i n )
.

Definition solver_partial_solve_wit_2_pure :=
(
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (added_values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (Int64Array.full added n added_values )
  **  ((( &( "added" ) )) # Ptr  |-> added)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "par" ) )) # Int  |-> par)
  **  (IntArray.full out i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (par <= 1) ”
  &&  “ (0 <= par) ”
) \/
(
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z)  (PreH1 : (par <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (par >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (n = ((@Zlength Z) (added_values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (Int64Array.full added n added_values )
  **  ((( &( "added" ) )) # Ptr  |-> added)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "par" ) )) # Int  |-> par)
  **  (IntArray.full out i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (0 <= par) ”
  &&  “ (par <= 1) ”
).

Definition solver_partial_solve_wit_2_pure_split_goal_1 :=
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z)  (PreH1 : (par <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (par >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (n = ((@Zlength Z) (added_values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (Int64Array.full added n added_values )
  **  ((( &( "added" ) )) # Ptr  |-> added)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "par" ) )) # Int  |-> par)
  **  (IntArray.full out i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (0 <= par) ”
.

Definition solver_partial_solve_wit_2_pure_split_goal_2 :=
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z)  (PreH1 : (par <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (par >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (n = ((@Zlength Z) (added_values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (Int64Array.full added n added_values )
  **  ((( &( "added" ) )) # Ptr  |-> added)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "par" ) )) # Int  |-> par)
  **  (IntArray.full out i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (par <= 1) ”
.

Definition solver_partial_solve_wit_2_aux :=
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (added_values)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (Int64Array.full added n added_values )
  **  (IntArray.full out i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (0 <= par) ”
  &&  “ (par <= 1) ”
  &&  “ (1 <= (Znth i added_values 0)) ”
  &&  “ ((Znth i added_values 0) <= 1000000000) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (added_values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par ) ”
  &&  (Int64Array.full added n added_values )
  **  (IntArray.full out i written )
  **  (IntArray.undef_seg out i n )
.

Definition solver_partial_solve_wit_2 := solver_partial_solve_wit_2_pure -> solver_partial_solve_wit_2_aux.

Definition solver_partial_solve_wit_3 :=
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (NextParity par (Znth i added_values 0) retval )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (added_values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (Int64Array.full added n added_values )
  **  (IntArray.full out i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (retval <> 0) ”
  &&  “ (NextParity par (Znth i added_values 0) retval ) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (added_values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par ) ”
  &&  (((out + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out (i + 1 ) n )
  **  (Int64Array.full added n added_values )
  **  (IntArray.full out i written )
.

Definition solver_partial_solve_wit_4 :=
forall (added_values: (@list Z)) (added: Z) (n: Z) (out: Z) (written: (@list Z)) (i: Z) (par: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (NextParity par (Znth i added_values 0) retval )) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Z) (added_values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par )),
  (Int64Array.full added n added_values )
  **  (IntArray.full out i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (retval = 0) ”
  &&  “ (NextParity par (Znth i added_values 0) retval ) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (added_values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j added_values 0)) /\ ((Znth j added_values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (SpiderPrefixState ((@sublist Z) (0) (i) (added_values)) written par ) ”
  &&  (((out + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out (i + 1 ) n )
  **  (Int64Array.full added n added_values )
  **  (IntArray.full out i written )
.

Module Type VC_Correct.


Axiom proof_of_next_parity_safety_wit_1 : next_parity_safety_wit_1.
Axiom proof_of_next_parity_safety_wit_2 : next_parity_safety_wit_2.
Axiom proof_of_next_parity_safety_wit_3 : next_parity_safety_wit_3.
Axiom proof_of_next_parity_safety_wit_4 : next_parity_safety_wit_4.
Axiom proof_of_next_parity_return_wit_1 : next_parity_return_wit_1.
Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Axiom proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.

End VC_Correct.
