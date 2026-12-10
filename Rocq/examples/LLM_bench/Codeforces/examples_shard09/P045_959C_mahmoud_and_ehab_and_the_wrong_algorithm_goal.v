From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
HoareFun ([i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as eu), (_ as ev))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )))
  (fun '((_ as n), ((_ as eu), (_ as ev))) retval =>
(orp
  (EX (out: ((@option (@list (Z * Z))) * (@option (@list (Z * Z)))))  (edges: (@list (Z * Z)))  (us: (@list Z))  (vs: (@list Z)) ,
  “ (Spec n out ) ”
  &&  “ (((@fst (@option (@list (Z * Z))) (@option (@list (Z * Z)))) (out)) = ((@Some (@list (Z * Z))) (edges))) ”
  &&  “ (retval = 1) ”
  &&  “ (((@Zlength (Z * Z)) (edges)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (us)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (vs)) = (n - 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (n - 1 ))) -> (((Znth i us 0) = ((@fst Z Z) ((Znth i edges inhabitant)))) /\ ((Znth i vs 0) = ((@snd Z Z) ((Znth i edges inhabitant)))))) ”
  &&  (IntArray.full eu (n - 1 ) us )
  **  (IntArray.full ev (n - 1 ) vs ))
  (EX (out_2: ((@option (@list (Z * Z))) * (@option (@list (Z * Z))))) ,
  “ (Spec n out_2 ) ”
  &&  “ (((@fst (@option (@list (Z * Z))) (@option (@list (Z * Z)))) (out_2)) = (@None (@list (Z * Z)))) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) ))))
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
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n < 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg eu 1 (n - 1 ) )
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (IntArray.undef_seg ev 1 (n - 1 ) )
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg eu 1 (n - 1 ) )
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ ((0 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (IntArray.undef_seg ev 1 (n - 1 ) )
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg eu 1 (n - 1 ) )
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (IntArray.undef_seg ev 1 (n - 1 ) )
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg eu 1 (n - 1 ) )
  **  ((( &( "m" ) )) # Int  |-> (0 + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg eu (1 + 1 ) (n - 1 ) )
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (IntArray.undef_seg ev 1 (n - 1 ) )
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> (0 + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_10 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg ev (1 + 1 ) (n - 1 ) )
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (IntArray.undef_seg eu (1 + 1 ) (n - 1 ) )
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> (0 + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (((0 + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 + 1 ) + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg ev (1 + 1 ) (n - 1 ) )
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (IntArray.undef_seg eu (1 + 1 ) (n - 1 ) )
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> (0 + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg ev (1 + 1 ) (n - 1 ) )
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (IntArray.undef_seg eu (1 + 1 ) (n - 1 ) )
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> ((0 + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg eu ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg ev (1 + 1 ) (n - 1 ) )
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> ((0 + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition solver_safety_wit_14 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg ev ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (IntArray.undef_seg eu ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> ((0 + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ ((((0 + 1 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 + 1 ) + 1 ) + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg ev ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (IntArray.undef_seg eu ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> ((0 + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg ev ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (IntArray.undef_seg eu ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> (((0 + 1 ) + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_17 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg eu (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (IntArray.undef_seg ev ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> (((0 + 1 ) + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition solver_safety_wit_18 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg ev (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 5)
  **  (IntArray.undef_seg eu (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> (((0 + 1 ) + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (((((0 + 1 ) + 1 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((0 + 1 ) + 1 ) + 1 ) + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg ev (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 5)
  **  (IntArray.undef_seg eu (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> (((0 + 1 ) + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg ev (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 5)
  **  (IntArray.undef_seg eu (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> ((((0 + 1 ) + 1 ) + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_21 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg eu ((((1 + 1 ) + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + (((((0 + 1 ) + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (IntArray.undef_seg ev (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 5)
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> ((((0 + 1 ) + 1 ) + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition solver_safety_wit_22 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg ev ((((1 + 1 ) + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + (((((0 + 1 ) + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 6)
  **  (IntArray.undef_seg eu ((((1 + 1 ) + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + (((((0 + 1 ) + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 5)
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> ((((0 + 1 ) + 1 ) + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ ((((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg ev ((((1 + 1 ) + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + (((((0 + 1 ) + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 6)
  **  (IntArray.undef_seg eu ((((1 + 1 ) + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + (((((0 + 1 ) + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 5)
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> ((((0 + 1 ) + 1 ) + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  ((( &( "v" ) )) # Int  |->_)
  **  (IntArray.undef_seg ev ((((1 + 1 ) + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + (((((0 + 1 ) + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 6)
  **  (IntArray.undef_seg eu ((((1 + 1 ) + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + (((((0 + 1 ) + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 5)
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "m" ) )) # Int  |-> (((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition solver_safety_wit_25 :=
forall (n: Z) (eu: Z) (ev: Z) (v: Z) (m: Z) (us: (@list Z)) (vs: (@list Z))  (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (m = (v - 2 ))) (PreH7 : (((@Zlength Z) (us)) = m)) (PreH8 : (((@Zlength Z) (vs)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 ))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.seg eu 0 m us )
  **  (IntArray.undef_seg eu m (n - 1 ) )
  **  (IntArray.seg ev 0 m vs )
  **  (IntArray.undef_seg ev m (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_26 :=
forall (n: Z) (eu: Z) (ev: Z) (v: Z) (m: Z) (us: (@list Z)) (vs: (@list Z))  (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (m = (v - 2 ))) (PreH7 : (((@Zlength Z) (us)) = m)) (PreH8 : (((@Zlength Z) (vs)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 ))))),
  (IntArray.seg ev 0 (m + 1 ) ((@app Z) (vs) (((@cons Z) (v) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (m + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (m + 1 ) ((@app Z) (us) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (m + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ ((m + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + 1 )) ”
.

Definition solver_safety_wit_27 :=
forall (n: Z) (eu: Z) (ev: Z) (v: Z) (m: Z) (us: (@list Z)) (vs: (@list Z))  (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (m = (v - 2 ))) (PreH7 : (((@Zlength Z) (us)) = m)) (PreH8 : (((@Zlength Z) (vs)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 ))))),
  (IntArray.seg ev 0 (m + 1 ) ((@app Z) (vs) (((@cons Z) (v) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (m + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (m + 1 ) ((@app Z) (us) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (m + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_28 :=
forall (n: Z) (eu: Z) (ev: Z) (v: Z) (m: Z) (us: (@list Z)) (vs: (@list Z))  (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (m = (v - 2 ))) (PreH7 : (((@Zlength Z) (us)) = m)) (PreH8 : (((@Zlength Z) (vs)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 ))))),
  (IntArray.seg ev 0 (m + 1 ) ((@app Z) (vs) (((@cons Z) (v) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (m + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (m + 1 ) ((@app Z) (us) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (m + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition solver_safety_wit_29 :=
forall (n: Z) (eu: Z) (ev: Z) (v: Z) (m: Z) (us: (@list Z)) (vs: (@list Z))  (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (m = (v - 2 ))) (PreH7 : (((@Zlength Z) (us)) = m)) (PreH8 : (((@Zlength Z) (vs)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 ))))),
  (IntArray.seg ev 0 (m + 1 ) ((@app Z) (vs) (((@cons Z) (v) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (m + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (m + 1 ) ((@app Z) (us) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (m + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_30 :=
forall (n: Z) (eu: Z) (ev: Z) (v: Z) (m: Z) (us: (@list Z)) (vs: (@list Z))  (PreH1 : (v > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (m = (v - 2 ))) (PreH7 : (((@Zlength Z) (us)) = m)) (PreH8 : (((@Zlength Z) (vs)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 ))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.seg eu 0 m us )
  **  (IntArray.undef_seg eu m (n - 1 ) )
  **  (IntArray.seg ev 0 m vs )
  **  (IntArray.undef_seg ev m (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg ev ((((1 + 1 ) + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + (((((0 + 1 ) + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 6)
  **  (IntArray.undef_seg eu ((((1 + 1 ) + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + (((((0 + 1 ) + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 5)
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
|--
  EX (us: (@list Z))  (vs: (@list Z)) ,
  “ (6 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (7 <= 7) ”
  &&  “ (7 <= (n + 1 )) ”
  &&  “ ((((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 ) = (7 - 2 )) ”
  &&  “ (((@Zlength Z) (us)) = (((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 )) ”
  &&  “ (((@Zlength Z) (vs)) = (((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 ))) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 )))) ”
  &&  (IntArray.seg eu 0 (((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 ) us )
  **  (IntArray.undef_seg eu (((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 (((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 ) vs )
  **  (IntArray.undef_seg ev (((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 ) (n - 1 ) )
) \/
(
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (3 <= INT_MAX)) (PreH2 : (1 <= INT_MAX)) (PreH3 : (4 <= INT_MAX)) (PreH4 : (5 <= INT_MAX)) (PreH5 : (2 <= INT_MAX)) (PreH6 : (6 <= INT_MAX)) (PreH7 : (3 >= INT_MIN)) (PreH8 : (1 >= INT_MIN)) (PreH9 : (4 >= INT_MIN)) (PreH10 : (5 >= INT_MIN)) (PreH11 : (2 >= INT_MIN)) (PreH12 : (6 >= INT_MIN)) (PreH13 : (n >= 6)) (PreH14 : (2 <= n)) (PreH15 : (n <= 100000)),
  (((ev + (((((0 + 1 ) + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 6)
  **  (((eu + (((((0 + 1 ) + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 5)
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
|--
  EX (us: (@list Z))  (vs: (@list Z)) ,
  “ (6 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (7 <= 7) ”
  &&  “ (7 <= (n + 1 )) ”
  &&  “ ((((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 ) = (7 - 2 )) ”
  &&  “ (((@Zlength Z) (us)) = (((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 )) ”
  &&  “ (((@Zlength Z) (vs)) = (((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 ))) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 )))) ”
  &&  (IntArray.seg eu 0 (((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 ) us )
  **  (IntArray.seg ev 0 (((((0 + 1 ) + 1 ) + 1 ) + 1 ) + 1 ) vs )
).

Definition solver_entail_wit_2 :=
(
forall (n: Z) (eu: Z) (ev: Z) (v: Z) (m: Z) (us: (@list Z)) (vs: (@list Z))  (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (m = (v - 2 ))) (PreH7 : (((@Zlength Z) (us)) = m)) (PreH8 : (((@Zlength Z) (vs)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 ))))),
  (IntArray.seg ev 0 (m + 1 ) ((@app Z) (vs) (((@cons Z) (v) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (m + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (m + 1 ) ((@app Z) (us) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (m + 1 ) (n - 1 ) )
|--
  EX (us_2: (@list Z))  (vs_2: (@list Z)) ,
  “ (6 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (7 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= (n + 1 )) ”
  &&  “ ((m + 1 ) = ((v + 1 ) - 2 )) ”
  &&  “ (((@Zlength Z) (us_2)) = (m + 1 )) ”
  &&  “ (((@Zlength Z) (vs_2)) = (m + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (m + 1 ))) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us_2 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us_2 0) = 1))) /\ ((Znth i vs_2 0) = (i + 2 )))) ”
  &&  (IntArray.seg eu 0 (m + 1 ) us_2 )
  **  (IntArray.undef_seg eu (m + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 (m + 1 ) vs_2 )
  **  (IntArray.undef_seg ev (m + 1 ) (n - 1 ) )
) \/
(
forall (n: Z) (v: Z) (m: Z) (us: (@list Z)) (vs: (@list Z))  (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (m = (v - 2 ))) (PreH7 : (((@Zlength Z) (us)) = m)) (PreH8 : (((@Zlength Z) (vs)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 ))))),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < (m + 1 ))) -> (((((i = 3) \/ (i = 4)) -> ((Znth i ((@app Z) (us) (((@cons Z) (1) ((@nil Z))))) 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i ((@app Z) (us) (((@cons Z) (1) ((@nil Z))))) 0) = 1))) /\ ((Znth i ((@app Z) (vs) (((@cons Z) (v) ((@nil Z))))) 0) = (i + 2 )))) ”
  &&  “ (((@Zlength Z) (((@app Z) (vs) (((@cons Z) (v) ((@nil Z))))))) = ((v - 2 ) + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (us) (((@cons Z) (1) ((@nil Z))))))) = ((v - 2 ) + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (n: Z) (v: Z) (m: Z) (us: (@list Z)) (vs: (@list Z))  (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (m = (v - 2 ))) (PreH7 : (((@Zlength Z) (us)) = m)) (PreH8 : (((@Zlength Z) (vs)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 ))))),
  forall (i : Z), (((0 <= i) /\ (i < (m + 1 ))) -> (((((i = 3) \/ (i = 4)) -> ((Znth i ((@app Z) (us) (((@cons Z) (1) ((@nil Z))))) 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i ((@app Z) (us) (((@cons Z) (1) ((@nil Z))))) 0) = 1))) /\ ((Znth i ((@app Z) (vs) (((@cons Z) (v) ((@nil Z))))) 0) = (i + 2 ))))
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (n: Z) (v: Z) (m: Z) (us: (@list Z)) (vs: (@list Z))  (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (m = (v - 2 ))) (PreH7 : (((@Zlength Z) (us)) = m)) (PreH8 : (((@Zlength Z) (vs)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 ))))),
  (((@Zlength Z) (((@app Z) (vs) (((@cons Z) (v) ((@nil Z))))))) = ((v - 2 ) + 1 ))
.

Definition solver_entail_wit_2_split_goal_3 :=
forall (n: Z) (v: Z) (m: Z) (us: (@list Z)) (vs: (@list Z))  (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (m = (v - 2 ))) (PreH7 : (((@Zlength Z) (us)) = m)) (PreH8 : (((@Zlength Z) (vs)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 ))))),
  (((@Zlength Z) (((@app Z) (us) (((@cons Z) (1) ((@nil Z))))))) = ((v - 2 ) + 1 ))
.

Definition solver_return_wit_1 :=
(
forall (n: Z) (eu: Z) (ev: Z) (v: Z) (m: Z) (us: (@list Z)) (vs: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (v > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (m = (v - 2 ))) (PreH7 : (((@Zlength Z) (us)) = m)) (PreH8 : (((@Zlength Z) (vs)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 ))))),
  (IntArray.seg eu 0 m us )
  **  (IntArray.undef_seg eu m (n - 1 ) )
  **  (IntArray.seg ev 0 m vs )
  **  (IntArray.undef_seg ev m (n - 1 ) )
|--
  EX (out: ((@option (@list (Z * Z))) * (@option (@list (Z * Z)))))  (edges: (@list (Z * Z)))  (us_2: (@list Z))  (vs_2: (@list Z)) ,
  “ (Spec n out ) ”
  &&  “ (((@fst (@option (@list (Z * Z))) (@option (@list (Z * Z)))) (out)) = ((@Some (@list (Z * Z))) (edges))) ”
  &&  “ (1 = 1) ”
  &&  “ (((@Zlength (Z * Z)) (edges)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (us_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (vs_2)) = (n - 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (n - 1 ))) -> (((Znth i us_2 0) = ((@fst Z Z) ((Znth i edges inhabitant)))) /\ ((Znth i vs_2 0) = ((@snd Z Z) ((Znth i edges inhabitant)))))) ”
  &&  (IntArray.full eu (n - 1 ) us_2 )
  **  (IntArray.full ev (n - 1 ) vs_2 )
) \/
(
forall (n: Z) (v: Z) (m: Z) (us: (@list Z)) (vs: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (v > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (m = (v - 2 ))) (PreH7 : (((@Zlength Z) (us)) = m)) (PreH8 : (((@Zlength Z) (vs)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 ))))),
  TT && emp 
|--
  EX (out: ((@option (@list (Z * Z))) * (@option (@list (Z * Z)))))  (edges: (@list (Z * Z))) ,
  “ (Spec n out ) ”
  &&  “ (((@fst (@option (@list (Z * Z))) (@option (@list (Z * Z)))) (out)) = ((@Some (@list (Z * Z))) (edges))) ”
  &&  “ (((@Zlength (Z * Z)) (edges)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (us)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (vs)) = (n - 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (n - 1 ))) -> (((Znth i us 0) = ((@fst Z Z) ((Znth i edges inhabitant)))) /\ ((Znth i vs 0) = ((@snd Z Z) ((Znth i edges inhabitant)))))) ”
  &&  emp
).

Definition solver_return_wit_2 :=
(
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n < 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  EX (out: ((@option (@list (Z * Z))) * (@option (@list (Z * Z))))) ,
  “ (Spec n out ) ”
  &&  “ (((@fst (@option (@list (Z * Z))) (@option (@list (Z * Z)))) (out)) = (@None (@list (Z * Z)))) ”
  &&  “ (0 = 0) ”
  &&  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
) \/
(
forall (n: Z)  (PreH1 : (n < 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  TT && emp 
|--
  EX (out: ((@option (@list (Z * Z))) * (@option (@list (Z * Z))))) ,
  “ (Spec n out ) ”
  &&  “ (((@fst (@option (@list (Z * Z))) (@option (@list (Z * Z)))) (out)) = (@None (@list (Z * Z)))) ”
  &&  emp
).

Definition solver_partial_solve_wit_1 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (n >= 6) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (((eu + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg eu 1 (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
.

Definition solver_partial_solve_wit_2 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg eu 1 (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (n >= 6) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (((ev + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ev 1 (n - 1 ) )
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg eu 1 (n - 1 ) )
.

Definition solver_partial_solve_wit_3 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (IntArray.undef_seg ev 1 (n - 1 ) )
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg eu 1 (n - 1 ) )
|--
  “ (n >= 6) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i eu (0 + 1 ) 1 (n - 1 ) )
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (IntArray.undef_seg ev 1 (n - 1 ) )
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
.

Definition solver_partial_solve_wit_4 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg eu (1 + 1 ) (n - 1 ) )
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (IntArray.undef_seg ev 1 (n - 1 ) )
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
|--
  “ (n >= 6) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i ev (0 + 1 ) 1 (n - 1 ) )
  **  (IntArray.undef_seg eu (1 + 1 ) (n - 1 ) )
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
.

Definition solver_partial_solve_wit_5 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg ev (1 + 1 ) (n - 1 ) )
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (IntArray.undef_seg eu (1 + 1 ) (n - 1 ) )
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
|--
  “ (n >= 6) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i eu ((0 + 1 ) + 1 ) (1 + 1 ) (n - 1 ) )
  **  (IntArray.undef_seg ev (1 + 1 ) (n - 1 ) )
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
.

Definition solver_partial_solve_wit_6 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg eu ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg ev (1 + 1 ) (n - 1 ) )
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
|--
  “ (n >= 6) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i ev ((0 + 1 ) + 1 ) (1 + 1 ) (n - 1 ) )
  **  (IntArray.undef_seg eu ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
.

Definition solver_partial_solve_wit_7 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg ev ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (IntArray.undef_seg eu ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
|--
  “ (n >= 6) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i eu (((0 + 1 ) + 1 ) + 1 ) ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (IntArray.undef_seg ev ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
.

Definition solver_partial_solve_wit_8 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg eu (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (IntArray.undef_seg ev ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
|--
  “ (n >= 6) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (((ev + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i ev (((0 + 1 ) + 1 ) + 1 ) ((1 + 1 ) + 1 ) (n - 1 ) )
  **  (IntArray.undef_seg eu (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
.

Definition solver_partial_solve_wit_9 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg ev (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 5)
  **  (IntArray.undef_seg eu (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
|--
  “ (n >= 6) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (((eu + (((((0 + 1 ) + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i eu ((((0 + 1 ) + 1 ) + 1 ) + 1 ) (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (IntArray.undef_seg ev (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 5)
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
.

Definition solver_partial_solve_wit_10 :=
forall (n: Z) (eu: Z) (ev: Z)  (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_seg eu ((((1 + 1 ) + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + (((((0 + 1 ) + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (IntArray.undef_seg ev (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((ev + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 5)
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
|--
  “ (n >= 6) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (((ev + (((((0 + 1 ) + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i ev ((((0 + 1 ) + 1 ) + 1 ) + 1 ) (((1 + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (IntArray.undef_seg eu ((((1 + 1 ) + 1 ) + 1 ) + 1 ) (n - 1 ) )
  **  (((eu + (((((0 + 1 ) + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 5)
  **  (((eu + ((((0 + 1 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 2)
  **  (((ev + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 4)
  **  (((eu + (((0 + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 3)
  **  (((eu + ((0 + 1 ) * sizeof(INT)))) # Int  |-> 1)
  **  (((ev + (0 * sizeof(INT)))) # Int  |-> 2)
  **  (((eu + (0 * sizeof(INT)))) # Int  |-> 1)
.

Definition solver_partial_solve_wit_11 :=
forall (n: Z) (eu: Z) (ev: Z) (v: Z) (m: Z) (us: (@list Z)) (vs: (@list Z))  (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (m = (v - 2 ))) (PreH7 : (((@Zlength Z) (us)) = m)) (PreH8 : (((@Zlength Z) (vs)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 ))))),
  (IntArray.seg eu 0 m us )
  **  (IntArray.undef_seg eu m (n - 1 ) )
  **  (IntArray.seg ev 0 m vs )
  **  (IntArray.undef_seg ev m (n - 1 ) )
|--
  “ (v <= n) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (7 <= v) ”
  &&  “ (v <= (n + 1 )) ”
  &&  “ (m = (v - 2 )) ”
  &&  “ (((@Zlength Z) (us)) = m) ”
  &&  “ (((@Zlength Z) (vs)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 )))) ”
  &&  (((eu + (m * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg eu (m + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 m us )
  **  (IntArray.seg ev 0 m vs )
  **  (IntArray.undef_seg ev m (n - 1 ) )
.

Definition solver_partial_solve_wit_12 :=
forall (n: Z) (eu: Z) (ev: Z) (v: Z) (m: Z) (us: (@list Z)) (vs: (@list Z))  (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (m = (v - 2 ))) (PreH7 : (((@Zlength Z) (us)) = m)) (PreH8 : (((@Zlength Z) (vs)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 ))))),
  (IntArray.seg eu 0 (m + 1 ) ((@app Z) (us) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (m + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 m vs )
  **  (IntArray.undef_seg ev m (n - 1 ) )
|--
  “ (v <= n) ”
  &&  “ (6 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (7 <= v) ”
  &&  “ (v <= (n + 1 )) ”
  &&  “ (m = (v - 2 )) ”
  &&  “ (((@Zlength Z) (us)) = m) ”
  &&  “ (((@Zlength Z) (vs)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((i = 3) \/ (i = 4)) -> ((Znth i us 0) = 2)) /\ (((i <> 3) /\ (i <> 4)) -> ((Znth i us 0) = 1))) /\ ((Znth i vs 0) = (i + 2 )))) ”
  &&  (((ev + (m * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ev (m + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (m + 1 ) ((@app Z) (us) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (m + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 m vs )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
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

End VC_Correct.
