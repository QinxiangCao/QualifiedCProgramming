From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P025_1384A_common_prefixes_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i8.[201]], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (prefix_lengths: (@list Z)),
HoareFun ([ * i32; i32;  * i8.[201]], void)%ctype
  (fun '((_ as a), ((_ as n), (_ as out))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50))) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  (IntArray.full a n prefix_lengths )
  **  (CharArray2.undef_full out (n + 1 ) 201 )))
  (fun '((_ as a), ((_ as n), (_ as out))) (_ : unit) =>
  (EX (out_spec: (@list (@list Z)))  (out_rows: (@list (@list Z))) ,
  “ (Spec prefix_lengths out_spec ) ”
  &&  “ (((@Zlength (@list Z)) (out_spec)) = (n + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (n + 1 ))) -> (((@Zlength Z) ((Znth i out_spec inhabitant))) = 200)) ”
  &&  “ (((@Zlength (@list Z)) (out_rows)) = (n + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (n + 1 ))) -> ((Znth i out_rows inhabitant) = ((@app Z) ((Znth i out_spec inhabitant)) (((@cons Z) (0) ((@nil Z))))))) ”
  &&  (IntArray.full a n prefix_lengths )
  **  (CharArray2.full out (n + 1 ) 201 out_rows )))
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
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.undef_full out (n + 1 ) 201 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (j: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH5 : (0 <= j)) (PreH6 : (j <= 200)) (PreH7 : (InitialRowProgress n j rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (200 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 200) ”
.

Definition solver_safety_wit_3 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row (0) (((@replace_Znth (@option Z)) (j) (((@Some Z) (97))) ((Znth 0 rows inhabitant)))) (rows)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n prefix_lengths )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row (0) (((@replace_Znth (@option Z)) (j) (((@Some Z) (97))) ((Znth 0 rows inhabitant)))) (rows)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n prefix_lengths )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (j: Z)  (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_6 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (j: Z)  (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_7 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (j: Z)  (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (j: Z)  (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (200 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 200) ”
.

Definition solver_safety_wit_9 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (j: Z)  (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row (0) (((@replace_Znth (@option Z)) (200) (((@Some Z) (0))) ((Znth 0 rows inhabitant)))) (rows)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full a n prefix_lengths )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_11 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (ProducedRows prefix_lengths (i + 1 ) rows )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= 201)) (PreH9 : (CopyProgress prefix_lengths i j rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (200 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 200) ”
.

Definition solver_safety_wit_13 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row ((i + 1 )) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth i rows inhabitant)))) (rows)) inhabitant)))) ((Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth i rows inhabitant)))) (rows)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n prefix_lengths )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row ((i + 1 )) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth i rows inhabitant)))) (rows)) inhabitant)))) ((Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth i rows inhabitant)))) (rows)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n prefix_lengths )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_17 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (k = (Znth i prefix_lengths 0))) (PreH8 : (0 <= k)) (PreH9 : (k <= 50)) (PreH10 : (CopyProgress prefix_lengths i 201 rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_18 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (k = (Znth i prefix_lengths 0))) (PreH8 : (0 <= k)) (PreH9 : (k <= 50)) (PreH10 : (CopyProgress prefix_lengths i 201 rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (k = (Znth i prefix_lengths 0))) (PreH8 : (0 <= k)) (PreH9 : (k <= 50)) (PreH10 : (CopyProgress prefix_lengths i 201 rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n prefix_lengths )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_20 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) = 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths 0))) (PreH9 : (0 <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n prefix_lengths )
|--
  “ (98 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 98) ”
.

Definition solver_safety_wit_21 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) <> 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths 0))) (PreH9 : (0 <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n prefix_lengths )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_22 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) = 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths 0))) (PreH9 : (0 <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row ((i + 1 )) (((@replace_Znth (@option Z)) (k) (((@Some Z) (98))) ((Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) inhabitant)))) ((Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n prefix_lengths )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) = 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths 0))) (PreH9 : (0 <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row ((i + 1 )) (((@replace_Znth (@option Z)) (k) (((@Some Z) (98))) ((Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) inhabitant)))) ((Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n prefix_lengths )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) <> 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths 0))) (PreH9 : (0 <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row ((i + 1 )) (((@replace_Znth (@option Z)) (k) (((@Some Z) (97))) ((Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) inhabitant)))) ((Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n prefix_lengths )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_25 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) <> 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths 0))) (PreH9 : (0 <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row ((i + 1 )) (((@replace_Znth (@option Z)) (k) (((@Some Z) (97))) ((Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) inhabitant)))) ((Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n prefix_lengths )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))),
  (IntArray.full a n prefix_lengths )
  **  (CharArray2.undef_full out (n + 1 ) 201 )
|--
  EX (rows: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 200) ”
  &&  “ (InitialRowProgress n 0 rows ) ”
  &&  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
) \/
(
forall (prefix_lengths: (@list Z)) (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))),
  (CharArray2.undef_full out (n + 1 ) 201 )
|--
  EX (rows: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 200) ”
  &&  “ (InitialRowProgress n 0 rows ) ”
  &&  (CharArray2.mixed_full out (n + 1 ) 201 rows )
).

Definition solver_entail_wit_2 :=
(
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row (0) (((@replace_Znth (@option Z)) (j) (((@Some Z) (97))) ((Znth 0 rows inhabitant)))) (rows)) )
  **  (IntArray.full a n prefix_lengths )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= 200) ”
  &&  “ (InitialRowProgress n (j + 1 ) rows_2 ) ”
  &&  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows_2 )
) \/
(
forall (prefix_lengths: (@list Z)) (n: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  TT && emp 
|--
  “ (InitialRowProgress n (j + 1 ) (Array2.replace_mixed_row (0) (((@replace_Znth (@option Z)) (j) (((@Some Z) (97))) ((Znth 0 rows inhabitant)))) (rows)) ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (prefix_lengths: (@list Z)) (n: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  (InitialRowProgress n (j + 1 ) (Array2.replace_mixed_row (0) (((@replace_Znth (@option Z)) (j) (((@Some Z) (97))) ((Znth 0 rows inhabitant)))) (rows)) )
.

Definition solver_entail_wit_3 :=
(
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row (0) (((@replace_Znth (@option Z)) (200) (((@Some Z) (0))) ((Znth 0 rows inhabitant)))) (rows)) )
  **  (IntArray.full a n prefix_lengths )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (ProducedRows prefix_lengths (0 + 1 ) rows_2 ) ”
  &&  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows_2 )
) \/
(
forall (prefix_lengths: (@list Z)) (n: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  TT && emp 
|--
  “ (ProducedRows prefix_lengths (0 + 1 ) (Array2.replace_mixed_row (0) (((@replace_Znth (@option Z)) (200) (((@Some Z) (0))) ((Znth 0 rows inhabitant)))) (rows)) ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (prefix_lengths: (@list Z)) (n: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  (ProducedRows prefix_lengths (0 + 1 ) (Array2.replace_mixed_row (0) (((@replace_Znth (@option Z)) (200) (((@Some Z) (0))) ((Znth 0 rows inhabitant)))) (rows)) )
.

Definition solver_entail_wit_4 :=
(
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (ProducedRows prefix_lengths (i + 1 ) rows )),
  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 201) ”
  &&  “ (CopyProgress prefix_lengths i 0 rows_2 ) ”
  &&  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows_2 )
) \/
(
forall (prefix_lengths: (@list Z)) (n: Z) (rows: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (ProducedRows prefix_lengths (i + 1 ) rows )),
  TT && emp 
|--
  “ (CopyProgress prefix_lengths i 0 rows ) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (prefix_lengths: (@list Z)) (n: Z) (rows: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (ProducedRows prefix_lengths (i + 1 ) rows )),
  (CopyProgress prefix_lengths i 0 rows )
.

Definition solver_entail_wit_5 :=
(
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row ((i + 1 )) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth i rows inhabitant)))) (rows)) inhabitant)))) ((Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth i rows inhabitant)))) (rows)))) )
  **  (IntArray.full a n prefix_lengths )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= 201) ”
  &&  “ (CopyProgress prefix_lengths i (j + 1 ) rows_2 ) ”
  &&  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows_2 )
) \/
(
forall (prefix_lengths: (@list Z)) (n: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows )),
  TT && emp 
|--
  “ (CopyProgress prefix_lengths i (j + 1 ) (Array2.replace_mixed_row ((i + 1 )) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth i rows inhabitant)))) (rows)) inhabitant)))) ((Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth i rows inhabitant)))) (rows)))) ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (prefix_lengths: (@list Z)) (n: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows )),
  (CopyProgress prefix_lengths i (j + 1 ) (Array2.replace_mixed_row ((i + 1 )) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth i rows inhabitant)))) (rows)) inhabitant)))) ((Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth i rows inhabitant)))) (rows)))) )
.

Definition solver_entail_wit_6 :=
(
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j > 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows )),
  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth i prefix_lengths 0) = (Znth i prefix_lengths 0)) ”
  &&  “ (0 <= (Znth i prefix_lengths 0)) ”
  &&  “ ((Znth i prefix_lengths 0) <= 50) ”
  &&  “ (CopyProgress prefix_lengths i 201 rows_2 ) ”
  &&  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows_2 )
) \/
(
forall (prefix_lengths: (@list Z)) (n: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j > 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows )),
  TT && emp 
|--
  “ (CopyProgress prefix_lengths i 201 rows ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (prefix_lengths: (@list Z)) (n: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j > 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows )),
  (CopyProgress prefix_lengths i 201 rows )
.

Definition solver_entail_wit_7_1 :=
(
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) = 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths 0))) (PreH9 : (0 <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row ((i + 1 )) (((@replace_Znth (@option Z)) (k) (((@Some Z) (98))) ((Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) inhabitant)))) ((Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)))) )
  **  (IntArray.full a n prefix_lengths )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (ProducedRows prefix_lengths ((i + 1 ) + 1 ) rows_2 ) ”
  &&  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows_2 )
) \/
(
forall (prefix_lengths: (@list Z)) (n: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) = 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths 0))) (PreH9 : (0 <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows )),
  TT && emp 
|--
  “ (ProducedRows prefix_lengths ((i + 1 ) + 1 ) (Array2.replace_mixed_row ((i + 1 )) (((@replace_Znth (@option Z)) (k) (((@Some Z) (98))) ((Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) inhabitant)))) ((Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)))) ) ”
  &&  emp
).

Definition solver_entail_wit_7_1_split_goal_1 :=
forall (prefix_lengths: (@list Z)) (n: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) = 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths 0))) (PreH9 : (0 <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows )),
  (ProducedRows prefix_lengths ((i + 1 ) + 1 ) (Array2.replace_mixed_row ((i + 1 )) (((@replace_Znth (@option Z)) (k) (((@Some Z) (98))) ((Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) inhabitant)))) ((Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)))) )
.

Definition solver_entail_wit_7_2 :=
(
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) <> 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths 0))) (PreH9 : (0 <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row ((i + 1 )) (((@replace_Znth (@option Z)) (k) (((@Some Z) (97))) ((Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) inhabitant)))) ((Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)))) )
  **  (IntArray.full a n prefix_lengths )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (ProducedRows prefix_lengths ((i + 1 ) + 1 ) rows_2 ) ”
  &&  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows_2 )
) \/
(
forall (prefix_lengths: (@list Z)) (n: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) <> 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths 0))) (PreH9 : (0 <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows )),
  TT && emp 
|--
  “ (ProducedRows prefix_lengths ((i + 1 ) + 1 ) (Array2.replace_mixed_row ((i + 1 )) (((@replace_Znth (@option Z)) (k) (((@Some Z) (97))) ((Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) inhabitant)))) ((Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)))) ) ”
  &&  emp
).

Definition solver_entail_wit_7_2_split_goal_1 :=
forall (prefix_lengths: (@list Z)) (n: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) <> 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths 0))) (PreH9 : (0 <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows )),
  (ProducedRows prefix_lengths ((i + 1 ) + 1 ) (Array2.replace_mixed_row ((i + 1 )) (((@replace_Znth (@option Z)) (k) (((@Some Z) (97))) ((Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) inhabitant)))) ((Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)))) )
.

Definition solver_return_wit_1 :=
(
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (ProducedRows prefix_lengths (i + 1 ) rows )),
  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  EX (out_spec: (@list (@list Z)))  (out_rows: (@list (@list Z))) ,
  “ (Spec prefix_lengths out_spec ) ”
  &&  “ (((@Zlength (@list Z)) (out_spec)) = (n + 1 )) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < (n + 1 ))) -> (((@Zlength Z) ((Znth i_2 out_spec inhabitant))) = 200)) ”
  &&  “ (((@Zlength (@list Z)) (out_rows)) = (n + 1 )) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < (n + 1 ))) -> ((Znth i_2 out_rows inhabitant) = ((@app Z) ((Znth i_2 out_spec inhabitant)) (((@cons Z) (0) ((@nil Z))))))) ”
  &&  (IntArray.full a n prefix_lengths )
  **  (CharArray2.full out (n + 1 ) 201 out_rows )
) \/
(
forall (prefix_lengths: (@list Z)) (n: Z) (rows: (@list (@list (@option Z)))) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (ProducedRows prefix_lengths (i + 1 ) rows )),
  TT && emp 
|--
  EX (out_spec: (@list (@list Z)))  (out_rows: (@list (@list Z))) ,
  “ (rows = (Array2.some_rows (out_rows))) ”
  &&  “ (Spec prefix_lengths out_spec ) ”
  &&  “ (((@Zlength (@list Z)) (out_spec)) = (((@Zlength Z) (prefix_lengths)) + 1 )) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < (((@Zlength Z) (prefix_lengths)) + 1 ))) -> (((@Zlength Z) ((Znth i_2 out_spec inhabitant))) = 200)) ”
  &&  “ (((@Zlength (@list Z)) (out_rows)) = (((@Zlength Z) (prefix_lengths)) + 1 )) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < (((@Zlength Z) (prefix_lengths)) + 1 ))) -> ((Znth i_2 out_rows inhabitant) = ((@app Z) ((Znth i_2 out_spec inhabitant)) (((@cons Z) (0) ((@nil Z))))))) ”
  &&  emp
).

Definition solver_partial_solve_wit_1 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (j < 200) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 200) ”
  &&  “ (InitialRowProgress n j rows ) ”
  &&  ((((out + (0 * (201 * sizeof(CHAR)))) + (j * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.mixed_missing_i (out + (0 * (201 * sizeof(CHAR)))) j 0 201 (Znth 0 rows inhabitant) )
  **  (CharArray2.mixed_missing_i out 0 0 (n + 1 ) 201 rows )
  **  (IntArray.full a n prefix_lengths )
.

Definition solver_partial_solve_wit_2 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50)))) (PreH6 : (0 <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows )),
  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (j >= 200) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 200) ”
  &&  “ (InitialRowProgress n j rows ) ”
  &&  ((((out + (0 * (201 * sizeof(CHAR)))) + (200 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.mixed_missing_i (out + (0 * (201 * sizeof(CHAR)))) 200 0 201 (Znth 0 rows inhabitant) )
  **  (CharArray2.mixed_missing_i out 0 0 (n + 1 ) 201 rows )
  **  (IntArray.full a n prefix_lengths )
.

Definition solver_partial_solve_wit_3_pure :=
(
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (Array2.mixed_def (Znth i rows inhabitant) j ) ”
) \/
(
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (j >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j <= 200)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j <= 201)) (PreH16 : (CopyProgress prefix_lengths i j rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (Array2.mixed_def (Znth i rows inhabitant) j ) ”
).

Definition solver_partial_solve_wit_3_pure_split_goal_1 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (j >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j <= 200)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j <= 201)) (PreH16 : (CopyProgress prefix_lengths i j rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (Array2.mixed_def (Znth i rows inhabitant) j ) ”
.

Definition solver_partial_solve_wit_3_aux :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows )),
  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (j <= 200) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 201) ”
  &&  “ (CopyProgress prefix_lengths i j rows ) ”
  &&  ((((out + (i * (201 * sizeof(CHAR)))) + (j * sizeof(CHAR)))) # Char  |-> (Array2.mixed_val ((Znth i rows inhabitant)) (j)))
  **  (CharArray.mixed_missing_i (out + (i * (201 * sizeof(CHAR)))) j 0 201 (Znth i rows inhabitant) )
  **  (CharArray2.mixed_missing_i out i 0 (n + 1 ) 201 rows )
  **  (IntArray.full a n prefix_lengths )
.

Definition solver_partial_solve_wit_3 := solver_partial_solve_wit_3_pure -> solver_partial_solve_wit_3_aux.

Definition solver_partial_solve_wit_4 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth i rows inhabitant)))) (rows)) )
  **  (IntArray.full a n prefix_lengths )
|--
  “ (j <= 200) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 201) ”
  &&  “ (CopyProgress prefix_lengths i j rows ) ”
  &&  ((((out + ((i + 1 ) * (201 * sizeof(CHAR)))) + (j * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.mixed_missing_i (out + ((i + 1 ) * (201 * sizeof(CHAR)))) j 0 201 (Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth i rows inhabitant)))) (rows)) inhabitant) )
  **  (CharArray2.mixed_missing_i out (i + 1 ) 0 (n + 1 ) 201 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (j))))) ((Znth i rows inhabitant)))) (rows)) )
  **  (IntArray.full a n prefix_lengths )
.

Definition solver_partial_solve_wit_5 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j > 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows )),
  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (j > 200) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 201) ”
  &&  “ (CopyProgress prefix_lengths i j rows ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i prefix_lengths 0))
  **  (IntArray.missing_i a i 0 n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
.

Definition solver_partial_solve_wit_6_pure :=
(
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (k = (Znth i prefix_lengths 0))) (PreH8 : (0 <= k)) (PreH9 : (k <= 50)) (PreH10 : (CopyProgress prefix_lengths i 201 rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (Array2.mixed_def (Znth i rows inhabitant) k ) ”
) \/
(
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (k <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (k = (Znth i prefix_lengths 0))) (PreH14 : (0 <= k)) (PreH15 : (k <= 50)) (PreH16 : (CopyProgress prefix_lengths i 201 rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (Array2.mixed_def (Znth i rows inhabitant) k ) ”
).

Definition solver_partial_solve_wit_6_pure_split_goal_1 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (k <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (k = (Znth i prefix_lengths 0))) (PreH14 : (0 <= k)) (PreH15 : (k <= 50)) (PreH16 : (CopyProgress prefix_lengths i 201 rows )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (Array2.mixed_def (Znth i rows inhabitant) k ) ”
.

Definition solver_partial_solve_wit_6_aux :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (k = (Znth i prefix_lengths 0))) (PreH8 : (0 <= k)) (PreH9 : (k <= 50)) (PreH10 : (CopyProgress prefix_lengths i 201 rows )),
  (IntArray.full a n prefix_lengths )
  **  (CharArray2.mixed_full out (n + 1 ) 201 rows )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (k = (Znth i prefix_lengths 0)) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (CopyProgress prefix_lengths i 201 rows ) ”
  &&  ((((out + (i * (201 * sizeof(CHAR)))) + (k * sizeof(CHAR)))) # Char  |-> (Array2.mixed_val ((Znth i rows inhabitant)) (k)))
  **  (CharArray.mixed_missing_i (out + (i * (201 * sizeof(CHAR)))) k 0 201 (Znth i rows inhabitant) )
  **  (CharArray2.mixed_missing_i out i 0 (n + 1 ) 201 rows )
  **  (IntArray.full a n prefix_lengths )
.

Definition solver_partial_solve_wit_6 := solver_partial_solve_wit_6_pure -> solver_partial_solve_wit_6_aux.

Definition solver_partial_solve_wit_7 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) = 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths 0))) (PreH9 : (0 <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) )
  **  (IntArray.full a n prefix_lengths )
|--
  “ ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) = 97) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (k = (Znth i prefix_lengths 0)) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (CopyProgress prefix_lengths i 201 rows ) ”
  &&  ((((out + ((i + 1 ) * (201 * sizeof(CHAR)))) + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.mixed_missing_i (out + ((i + 1 ) * (201 * sizeof(CHAR)))) k 0 201 (Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) inhabitant) )
  **  (CharArray2.mixed_missing_i out (i + 1 ) 0 (n + 1 ) 201 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) )
  **  (IntArray.full a n prefix_lengths )
.

Definition solver_partial_solve_wit_8 :=
forall (prefix_lengths: (@list Z)) (a: Z) (n: Z) (out: Z) (rows: (@list (@list (@option Z)))) (i: Z) (k: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) <> 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (prefix_lengths)))) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths 0))) (PreH9 : (0 <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows )),
  (CharArray2.mixed_full out (n + 1 ) 201 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) )
  **  (IntArray.full a n prefix_lengths )
|--
  “ ((Array2.mixed_val ((Znth i rows inhabitant)) (k)) <> 97) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> ((0 <= (Znth r prefix_lengths 0)) /\ ((Znth r prefix_lengths 0) <= 50))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (k = (Znth i prefix_lengths 0)) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 50) ”
  &&  “ (CopyProgress prefix_lengths i 201 rows ) ”
  &&  ((((out + ((i + 1 ) * (201 * sizeof(CHAR)))) + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.mixed_missing_i (out + ((i + 1 ) * (201 * sizeof(CHAR)))) k 0 201 (Znth (i + 1 ) (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) inhabitant) )
  **  (CharArray2.mixed_missing_i out (i + 1 ) 0 (n + 1 ) 201 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (k) (((@Some Z) ((Array2.mixed_val ((Znth i rows inhabitant)) (k))))) ((Znth i rows inhabitant)))) (rows)) )
  **  (IntArray.full a n prefix_lengths )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3_pure : solver_partial_solve_wit_3_pure.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6_pure : solver_partial_solve_wit_6_pure.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.

End VC_Correct.
