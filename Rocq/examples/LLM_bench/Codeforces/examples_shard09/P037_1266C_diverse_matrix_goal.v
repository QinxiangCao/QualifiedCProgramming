From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32;  * i32], i32)%ctype
  (fun '((_ as r), ((_ as c), (_ as m))) =>
  (“ (1 <= r) ”
  &&  “ (r <= 500) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 500) ”
  &&  (IntArray2.undef_full m r c )))
  (fun '((_ as r), ((_ as c), (_ as m))) retval =>
(orp
  (EX (out_spec: (@option (@list (@list Z))))  (matrix: (@list (@list Z))) ,
  “ (Spec r c out_spec ) ”
  &&  “ (out_spec = ((@Some (@list (@list Z))) (matrix))) ”
  &&  “ (retval = 1) ”
  &&  (IntArray2.full m r c matrix ))
  (EX (out_spec_2: (@option (@list (@list Z)))) ,
  “ (Spec r c out_spec_2 ) ”
  &&  “ (out_spec_2 = (@None (@list (@list Z)))) ”
  &&  “ (retval = 0) ”
  &&  (IntArray2.undef_full m r c ))))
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
forall (r: Z) (c: Z) (m: Z)  (PreH1 : (1 <= r)) (PreH2 : (r <= 500)) (PreH3 : (1 <= c)) (PreH4 : (c <= 500)),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  (IntArray2.undef_full m r c )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_2 :=
forall (r: Z) (c: Z) (m: Z)  (PreH1 : (r = 1)) (PreH2 : (1 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  (IntArray2.undef_full m r c )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
forall (r: Z) (c: Z) (m: Z)  (PreH1 : (c = 1)) (PreH2 : (r = 1)) (PreH3 : (1 <= r)) (PreH4 : (r <= 500)) (PreH5 : (1 <= c)) (PreH6 : (c <= 500)),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  (IntArray2.undef_full m r c )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z))))  (PreH1 : (ConstructionPrefix r c rows 0 )) (PreH2 : (r <> 1)) (PreH3 : (1 <= r)) (PreH4 : (r <= 500)) (PreH5 : (1 <= c)) (PreH6 : (c <= 500)),
  (IntArray2.mixed_full m r c rows )
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z))))  (PreH1 : (ConstructionPrefix r c rows 0 )) (PreH2 : (c <> 1)) (PreH3 : (r = 1)) (PreH4 : (1 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)),
  (IntArray2.mixed_full m r c rows )
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z))))  (PreH1 : (r = 1)) (PreH2 : (ConstructionPrefix r c rows 0 )) (PreH3 : (r <> 1)) (PreH4 : (1 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)),
  (IntArray2.mixed_full m r c rows )
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
|--
  “ False ”
.

Definition solver_safety_wit_7 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z))))  (PreH1 : (r <> 1)) (PreH2 : (ConstructionPrefix r c rows 0 )) (PreH3 : (c <> 1)) (PreH4 : (r = 1)) (PreH5 : (1 <= r)) (PreH6 : (r <= 500)) (PreH7 : (1 <= c)) (PreH8 : (c <= 500)),
  (IntArray2.mixed_full m r c rows )
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
|--
  “ False ”
.

Definition solver_safety_wit_8 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z))))  `(Inhabited (@list (@option Z))) (PreH1 : (r = 1)) (PreH2 : (2 <= c)) (PreH3 : (c <= 500)) (PreH4 : (ConstructionPrefix r c rows 0 )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  (IntArray.mixed_full m c (Znth 0 rows inhabitant) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1 ))) (PreH7 : (0 <= (j - 1 ))) (PreH8 : ((j - 1 ) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1 ) )),
  (IntArray.mixed_full m c ((@replace_Znth (@option Z)) ((j - 1 )) (((@Some Z) ((j + 1 )))) ((Znth 0 rows inhabitant))) )
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1 ))) (PreH7 : (0 <= (j - 1 ))) (PreH8 : ((j - 1 ) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1 ) )),
  (IntArray.mixed_full m c ((@replace_Znth (@option Z)) ((j - 1 )) (((@Some Z) ((j + 1 )))) ((Znth 0 rows inhabitant))) )
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1 ))) (PreH7 : (0 <= (j - 1 ))) (PreH8 : ((j - 1 ) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1 ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_full m c (Znth 0 rows inhabitant) )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1 ))) (PreH7 : (0 <= (j - 1 ))) (PreH8 : ((j - 1 ) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1 ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_full m c (Znth 0 rows inhabitant) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1 ))) (PreH7 : (0 <= (j - 1 ))) (PreH8 : ((j - 1 ) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1 ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_full m c (Znth 0 rows inhabitant) )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1 ))) (PreH7 : (0 <= (j - 1 ))) (PreH8 : ((j - 1 ) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1 ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.mixed_full m c (Znth 0 rows inhabitant) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j > c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1 ))) (PreH7 : (0 <= (j - 1 ))) (PreH8 : ((j - 1 ) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1 ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  (IntArray.mixed_full m c (Znth 0 rows inhabitant) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z))))  (PreH1 : (r <> 1)) (PreH2 : (ConstructionPrefix r c rows 0 )) (PreH3 : (r <> 1)) (PreH4 : (1 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray2.mixed_full m r c rows )
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_17 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i <= r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1 ))) (PreH8 : (0 <= ((i - 1 ) * c ))) (PreH9 : (((i - 1 ) * c ) <= (r * c ))) (PreH10 : ((r * c ) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1 ) * c ) )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.mixed_full m r c rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j > c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.mixed_full m r c rows )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j > c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.mixed_full m r c rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  (((m + ((((i - 1 ) * c ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((c + i ) * j ))
  **  (IntArray.mixed_missing_i (m + (((i - 1 ) * c ) * sizeof(INT))) (j - 1 ) 0 c (Znth (i - 1 ) rows inhabitant) )
  **  (IntArray2.mixed_missing_i m (i - 1 ) 0 r c rows )
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  (((m + ((((i - 1 ) * c ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((c + i ) * j ))
  **  (IntArray.mixed_missing_i (m + (((i - 1 ) * c ) * sizeof(INT))) (j - 1 ) 0 c (Znth (i - 1 ) rows inhabitant) )
  **  (IntArray2.mixed_missing_i m (i - 1 ) 0 r c rows )
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.mixed_full m r c rows )
|--
  “ ((((i - 1 ) * c ) + (j - 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * c ) + (j - 1 ) )) ”
.

Definition solver_safety_wit_23 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.mixed_full m r c rows )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition solver_safety_wit_24 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.mixed_full m r c rows )
|--
  “ (((i - 1 ) * c ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * c )) ”
.

Definition solver_safety_wit_25 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.mixed_full m r c rows )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_26 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.mixed_full m r c rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_27 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.mixed_full m r c rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_28 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.mixed_full m r c rows )
|--
  “ (((c + i ) * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c + i ) * j )) ”
.

Definition solver_safety_wit_29 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.mixed_full m r c rows )
|--
  “ ((c + i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + i )) ”
.

Definition solver_safety_wit_30 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i > r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1 ))) (PreH8 : (0 <= ((i - 1 ) * c ))) (PreH9 : (((i - 1 ) * c ) <= (r * c ))) (PreH10 : ((r * c ) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1 ) * c ) )),
  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  (IntArray2.mixed_full m r c rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z))))  `(Inhabited (@list (@option Z))) (PreH1 : (r = 1)) (PreH2 : (ConstructionPrefix r c rows 0 )) (PreH3 : (c <> 1)) (PreH4 : (r = 1)) (PreH5 : (1 <= r)) (PreH6 : (r <= 500)) (PreH7 : (1 <= c)) (PreH8 : (c <= 500)),
  (IntArray2.mixed_full m r c rows )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (r = 1) ”
  &&  “ (2 <= c) ”
  &&  “ (c <= 500) ”
  &&  “ (ConstructionPrefix r c rows_2 0 ) ”
  &&  (IntArray.mixed_full m c (Znth 0 rows_2 inhabitant) )
) \/
(
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z))))  `(Inhabited (@list (@option Z))) (PreH1 : (r = 1)) (PreH2 : (ConstructionPrefix r c rows 0 )) (PreH3 : (c <> 1)) (PreH4 : (r = 1)) (PreH5 : (1 <= r)) (PreH6 : (r <= 500)) (PreH7 : (1 <= c)) (PreH8 : (c <= 500)),
  (IntArray2.mixed_full m r c rows )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (r = 1) ”
  &&  “ (2 <= c) ”
  &&  “ (c <= 500) ”
  &&  “ (ConstructionPrefix r c rows_2 0 ) ”
  &&  (IntArray.mixed_full m c (Znth 0 rows_2 inhabitant) )
).

Definition solver_entail_wit_2 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z))))  `(Inhabited (@list (@option Z))) (PreH1 : (r = 1)) (PreH2 : (2 <= c)) (PreH3 : (c <= 500)) (PreH4 : (ConstructionPrefix r c rows 0 )),
  (IntArray.mixed_full m c (Znth 0 rows inhabitant) )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (r = 1) ”
  &&  “ (2 <= c) ”
  &&  “ (c <= 500) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (c + 1 )) ”
  &&  “ (0 <= (1 - 1 )) ”
  &&  “ ((1 - 1 ) <= c) ”
  &&  “ (ConstructionPrefix r c rows_2 (1 - 1 ) ) ”
  &&  (IntArray.mixed_full m c (Znth 0 rows_2 inhabitant) )
.

Definition solver_entail_wit_3 :=
(
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1 ))) (PreH7 : (0 <= (j - 1 ))) (PreH8 : ((j - 1 ) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1 ) )),
  (IntArray.mixed_full m c ((@replace_Znth (@option Z)) ((j - 1 )) (((@Some Z) ((j + 1 )))) ((Znth 0 rows inhabitant))) )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (r = 1) ”
  &&  “ (2 <= c) ”
  &&  “ (c <= 500) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (c + 1 )) ”
  &&  “ (0 <= ((j + 1 ) - 1 )) ”
  &&  “ (((j + 1 ) - 1 ) <= c) ”
  &&  “ (ConstructionPrefix r c rows_2 ((j + 1 ) - 1 ) ) ”
  &&  (IntArray.mixed_full m c (Znth 0 rows_2 inhabitant) )
) \/
(
forall (r: Z) (c: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1 ))) (PreH7 : (0 <= (j - 1 ))) (PreH8 : ((j - 1 ) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1 ) )),
  TT && emp 
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (((@replace_Znth (@option Z)) ((j - 1 )) (((@Some Z) ((j + 1 )))) ((Znth 0 rows inhabitant))) = (Znth 0 rows_2 inhabitant)) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (c + 1 )) ”
  &&  “ (0 <= ((j + 1 ) - 1 )) ”
  &&  “ (((j + 1 ) - 1 ) <= c) ”
  &&  “ (ConstructionPrefix 1 c rows_2 ((j + 1 ) - 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_4 :=
(
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z))))  (PreH1 : (r <> 1)) (PreH2 : (ConstructionPrefix r c rows 0 )) (PreH3 : (r <> 1)) (PreH4 : (1 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)),
  (IntArray2.mixed_full m r c rows )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (2 <= r) ”
  &&  “ (r <= 500) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 500) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (r + 1 )) ”
  &&  “ (0 <= ((1 - 1 ) * c )) ”
  &&  “ (((1 - 1 ) * c ) <= (r * c )) ”
  &&  “ ((r * c ) <= 250000) ”
  &&  “ (ConstructionPrefix r c rows_2 ((1 - 1 ) * c ) ) ”
  &&  (IntArray2.mixed_full m r c rows_2 )
) \/
(
forall (r: Z) (c: Z) (rows: (@list (@list (@option Z))))  (PreH1 : (r <> 1)) (PreH2 : (ConstructionPrefix r c rows 0 )) (PreH3 : (r <> 1)) (PreH4 : (1 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)),
  TT && emp 
|--
  “ (ConstructionPrefix r c rows ((1 - 1 ) * c ) ) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (r: Z) (c: Z) (rows: (@list (@list (@option Z))))  (PreH1 : (r <> 1)) (PreH2 : (ConstructionPrefix r c rows 0 )) (PreH3 : (r <> 1)) (PreH4 : (1 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)),
  (ConstructionPrefix r c rows ((1 - 1 ) * c ) )
.

Definition solver_entail_wit_5 :=
(
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i <= r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1 ))) (PreH8 : (0 <= ((i - 1 ) * c ))) (PreH9 : (((i - 1 ) * c ) <= (r * c ))) (PreH10 : ((r * c ) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1 ) * c ) )),
  (IntArray2.mixed_full m r c rows )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (2 <= r) ”
  &&  “ (r <= 500) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 500) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= r) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (c + 1 )) ”
  &&  “ (0 <= (((i - 1 ) * c ) + (1 - 1 ) )) ”
  &&  “ ((((i - 1 ) * c ) + (1 - 1 ) ) <= (r * c )) ”
  &&  “ ((r * c ) <= 250000) ”
  &&  “ (1 <= ((c + i ) * 1 )) ”
  &&  “ ((1 <= c) -> (((c + i ) * 1 ) <= 500000)) ”
  &&  “ (ConstructionPrefix r c rows_2 (((i - 1 ) * c ) + (1 - 1 ) ) ) ”
  &&  (IntArray2.mixed_full m r c rows_2 )
) \/
(
forall (r: Z) (c: Z) (rows: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i <= r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1 ))) (PreH8 : (0 <= ((i - 1 ) * c ))) (PreH9 : (((i - 1 ) * c ) <= (r * c ))) (PreH10 : ((r * c ) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1 ) * c ) )),
  TT && emp 
|--
  “ (ConstructionPrefix r c rows (((i - 1 ) * c ) + (1 - 1 ) ) ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (r: Z) (c: Z) (rows: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i <= r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1 ))) (PreH8 : (0 <= ((i - 1 ) * c ))) (PreH9 : (((i - 1 ) * c ) <= (r * c ))) (PreH10 : ((r * c ) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1 ) * c ) )),
  (ConstructionPrefix r c rows (((i - 1 ) * c ) + (1 - 1 ) ) )
.

Definition solver_entail_wit_6 :=
(
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j > c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  (IntArray2.mixed_full m r c rows )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (2 <= r) ”
  &&  “ (r <= 500) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 500) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (r + 1 )) ”
  &&  “ (0 <= (((i + 1 ) - 1 ) * c )) ”
  &&  “ ((((i + 1 ) - 1 ) * c ) <= (r * c )) ”
  &&  “ ((r * c ) <= 250000) ”
  &&  “ (ConstructionPrefix r c rows_2 (((i + 1 ) - 1 ) * c ) ) ”
  &&  (IntArray2.mixed_full m r c rows_2 )
) \/
(
forall (r: Z) (c: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j > c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  TT && emp 
|--
  “ (ConstructionPrefix r c rows (((i + 1 ) - 1 ) * c ) ) ”
  &&  “ ((((i + 1 ) - 1 ) * c ) <= (r * c )) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (r: Z) (c: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j > c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  (ConstructionPrefix r c rows (((i + 1 ) - 1 ) * c ) )
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (r: Z) (c: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  (PreH1 : (j > c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  ((((i + 1 ) - 1 ) * c ) <= (r * c ))
.

Definition solver_entail_wit_7 :=
(
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  (((m + ((((i - 1 ) * c ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((c + i ) * j ))
  **  (IntArray.mixed_missing_i (m + (((i - 1 ) * c ) * sizeof(INT))) (j - 1 ) 0 c (Znth (i - 1 ) rows inhabitant) )
  **  (IntArray2.mixed_missing_i m (i - 1 ) 0 r c rows )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (2 <= r) ”
  &&  “ (r <= 500) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 500) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= r) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (c + 1 )) ”
  &&  “ (0 <= (((i - 1 ) * c ) + ((j + 1 ) - 1 ) )) ”
  &&  “ ((((i - 1 ) * c ) + ((j + 1 ) - 1 ) ) <= (r * c )) ”
  &&  “ ((r * c ) <= 250000) ”
  &&  “ (1 <= ((c + i ) * (j + 1 ) )) ”
  &&  “ (((j + 1 ) <= c) -> (((c + i ) * (j + 1 ) ) <= 500000)) ”
  &&  “ (ConstructionPrefix r c rows_2 (((i - 1 ) * c ) + ((j + 1 ) - 1 ) ) ) ”
  &&  (IntArray2.mixed_full m r c rows_2 )
) \/
(
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (((c + i ) * j ) <= INT_MAX)) (PreH2 : (((c + i ) * j ) >= INT_MIN)) (PreH3 : (j <= c)) (PreH4 : (2 <= r)) (PreH5 : (r <= 500)) (PreH6 : (1 <= c)) (PreH7 : (c <= 500)) (PreH8 : (1 <= i)) (PreH9 : (i <= r)) (PreH10 : (1 <= j)) (PreH11 : (j <= (c + 1 ))) (PreH12 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH13 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH14 : ((r * c ) <= 250000)) (PreH15 : (1 <= ((c + i ) * j ))) (PreH16 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH17 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  (((m + ((((i - 1 ) * c ) + (j - 1 ) ) * sizeof(INT)))) # Int  |-> ((c + i ) * j ))
  **  (IntArray.mixed_missing_i (m + (((i - 1 ) * c ) * sizeof(INT))) (j - 1 ) 0 c (Znth (i - 1 ) rows inhabitant) )
  **  (IntArray2.mixed_missing_i m (i - 1 ) 0 r c rows )
|--
  EX (rows_2: (@list (@list (@option Z)))) ,
  “ (2 <= r) ”
  &&  “ (r <= 500) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 500) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= r) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (c + 1 )) ”
  &&  “ (0 <= (((i - 1 ) * c ) + ((j + 1 ) - 1 ) )) ”
  &&  “ ((((i - 1 ) * c ) + ((j + 1 ) - 1 ) ) <= (r * c )) ”
  &&  “ ((r * c ) <= 250000) ”
  &&  “ (1 <= ((c + i ) * (j + 1 ) )) ”
  &&  “ (((j + 1 ) <= c) -> (((c + i ) * (j + 1 ) ) <= 500000)) ”
  &&  “ (ConstructionPrefix r c rows_2 (((i - 1 ) * c ) + ((j + 1 ) - 1 ) ) ) ”
  &&  (IntArray2.mixed_full m r c rows_2 )
).

Definition solver_return_wit_1 :=
(
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i > r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1 ))) (PreH8 : (0 <= ((i - 1 ) * c ))) (PreH9 : (((i - 1 ) * c ) <= (r * c ))) (PreH10 : ((r * c ) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1 ) * c ) )),
  (IntArray2.mixed_full m r c rows )
|--
  EX (out_spec: (@option (@list (@list Z))))  (matrix: (@list (@list Z))) ,
  “ (Spec r c out_spec ) ”
  &&  “ (out_spec = ((@Some (@list (@list Z))) (matrix))) ”
  &&  “ (1 = 1) ”
  &&  (IntArray2.full m r c matrix )
) \/
(
forall (r: Z) (c: Z) (rows: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i > r)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= (r + 1 ))) (PreH8 : (0 <= ((i - 1 ) * c ))) (PreH9 : (((i - 1 ) * c ) <= (r * c ))) (PreH10 : ((r * c ) <= 250000)) (PreH11 : (ConstructionPrefix r c rows ((i - 1 ) * c ) )),
  TT && emp 
|--
  EX (matrix: (@list (@list Z))) ,
  “ (rows = (Array2.some_rows (matrix))) ”
  &&  “ (Spec r c ((@Some (@list (@list Z))) (matrix)) ) ”
  &&  emp
).

Definition solver_return_wit_2 :=
(
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j > c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1 ))) (PreH7 : (0 <= (j - 1 ))) (PreH8 : ((j - 1 ) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1 ) )),
  (IntArray.mixed_full m c (Znth 0 rows inhabitant) )
|--
  EX (out_spec: (@option (@list (@list Z))))  (matrix: (@list (@list Z))) ,
  “ (Spec r c out_spec ) ”
  &&  “ (out_spec = ((@Some (@list (@list Z))) (matrix))) ”
  &&  “ (1 = 1) ”
  &&  (IntArray2.full m r c matrix )
) \/
(
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j > c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1 ))) (PreH7 : (0 <= (j - 1 ))) (PreH8 : ((j - 1 ) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1 ) )),
  (IntArray.mixed_full m c (Znth 0 rows inhabitant) )
|--
  EX (matrix: (@list (@list Z))) ,
  “ (Spec r c ((@Some (@list (@list Z))) (matrix)) ) ”
  &&  (IntArray2.full m r c matrix )
).

Definition solver_return_wit_3 :=
(
forall (r: Z) (c: Z) (m: Z)  (PreH1 : (c = 1)) (PreH2 : (r = 1)) (PreH3 : (1 <= r)) (PreH4 : (r <= 500)) (PreH5 : (1 <= c)) (PreH6 : (c <= 500)),
  (IntArray2.undef_full m r c )
|--
  EX (out_spec: (@option (@list (@list Z)))) ,
  “ (Spec r c out_spec ) ”
  &&  “ (out_spec = (@None (@list (@list Z)))) ”
  &&  “ (0 = 0) ”
  &&  (IntArray2.undef_full m r c )
) \/
(
forall (r: Z) (c: Z)  (PreH1 : (c = 1)) (PreH2 : (r = 1)) (PreH3 : (1 <= r)) (PreH4 : (r <= 500)) (PreH5 : (1 <= c)) (PreH6 : (c <= 500)),
  TT && emp 
|--
  “ (Spec 1 1 (@None (@list (@list Z))) ) ”
  &&  emp
).

Definition solver_return_wit_3_split_goal_1 :=
forall (r: Z) (c: Z)  (PreH1 : (c = 1)) (PreH2 : (r = 1)) (PreH3 : (1 <= r)) (PreH4 : (r <= 500)) (PreH5 : (1 <= c)) (PreH6 : (c <= 500)),
  (Spec 1 1 (@None (@list (@list Z))) )
.

Definition solver_partial_solve_wit_1 :=
forall (r: Z) (c: Z) (m: Z)  (PreH1 : (c <> 1)) (PreH2 : (r = 1)) (PreH3 : (1 <= r)) (PreH4 : (r <= 500)) (PreH5 : (1 <= c)) (PreH6 : (c <= 500)),
  (IntArray2.undef_full m r c )
|--
  “ (c <> 1) ”
  &&  “ (r = 1) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= 500) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 500) ”
  &&  (IntArray2.undef_full m r c )
.

Definition solver_partial_solve_wit_2 :=
forall (r: Z) (c: Z) (m: Z)  (PreH1 : (r <> 1)) (PreH2 : (1 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)),
  (IntArray2.undef_full m r c )
|--
  “ (r <> 1) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= 500) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 500) ”
  &&  (IntArray2.undef_full m r c )
.

Definition solver_partial_solve_wit_3 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= c)) (PreH2 : (r = 1)) (PreH3 : (2 <= c)) (PreH4 : (c <= 500)) (PreH5 : (1 <= j)) (PreH6 : (j <= (c + 1 ))) (PreH7 : (0 <= (j - 1 ))) (PreH8 : ((j - 1 ) <= c)) (PreH9 : (ConstructionPrefix r c rows (j - 1 ) )),
  (IntArray.mixed_full m c (Znth 0 rows inhabitant) )
|--
  “ (j <= c) ”
  &&  “ (r = 1) ”
  &&  “ (2 <= c) ”
  &&  “ (c <= 500) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (c + 1 )) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) <= c) ”
  &&  “ (ConstructionPrefix r c rows (j - 1 ) ) ”
  &&  (((m + ((j - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i m (j - 1 ) 0 c (Znth 0 rows inhabitant) )
.

Definition solver_partial_solve_wit_4 :=
forall (r: Z) (c: Z) (m: Z) (rows: (@list (@list (@option Z)))) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (j <= c)) (PreH2 : (2 <= r)) (PreH3 : (r <= 500)) (PreH4 : (1 <= c)) (PreH5 : (c <= 500)) (PreH6 : (1 <= i)) (PreH7 : (i <= r)) (PreH8 : (1 <= j)) (PreH9 : (j <= (c + 1 ))) (PreH10 : (0 <= (((i - 1 ) * c ) + (j - 1 ) ))) (PreH11 : ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c ))) (PreH12 : ((r * c ) <= 250000)) (PreH13 : (1 <= ((c + i ) * j ))) (PreH14 : ((j <= c) -> (((c + i ) * j ) <= 500000))) (PreH15 : (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) )),
  (IntArray2.mixed_full m r c rows )
|--
  “ (j <= c) ”
  &&  “ (2 <= r) ”
  &&  “ (r <= 500) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 500) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= r) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= (c + 1 )) ”
  &&  “ (0 <= (((i - 1 ) * c ) + (j - 1 ) )) ”
  &&  “ ((((i - 1 ) * c ) + (j - 1 ) ) <= (r * c )) ”
  &&  “ ((r * c ) <= 250000) ”
  &&  “ (1 <= ((c + i ) * j )) ”
  &&  “ ((j <= c) -> (((c + i ) * j ) <= 500000)) ”
  &&  “ (ConstructionPrefix r c rows (((i - 1 ) * c ) + (j - 1 ) ) ) ”
  &&  (((m + ((((i - 1 ) * c ) + (j - 1 ) ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i (m + (((i - 1 ) * c ) * sizeof(INT))) (j - 1 ) 0 c (Znth (i - 1 ) rows inhabitant) )
  **  (IntArray2.mixed_missing_i m (i - 1 ) 0 r c rows )
.

Definition solver_which_implies_wit_1 :=
(
forall (r: Z) (c: Z) (m: Z) ,
  (IntArray2.undef_full m r c )
|--
  EX (rows: (@list (@list (@option Z)))) ,
  “ (ConstructionPrefix r c rows 0 ) ”
  &&  (IntArray2.mixed_full m r c rows )
) \/
(
forall (r: Z) (c: Z) (m: Z) ,
  (IntArray2.undef_full m r c )
|--
  EX (rows: (@list (@list (@option Z)))) ,
  “ (ConstructionPrefix r c rows 0 ) ”
  &&  (IntArray2.mixed_full m r c rows )
).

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
Axiom proof_of_solver_safety_wit_26 : solver_safety_wit_26.
Axiom proof_of_solver_safety_wit_27 : solver_safety_wit_27.
Axiom proof_of_solver_safety_wit_28 : solver_safety_wit_28.
Axiom proof_of_solver_safety_wit_29 : solver_safety_wit_29.
Axiom proof_of_solver_safety_wit_30 : solver_safety_wit_30.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1.

End VC_Correct.
