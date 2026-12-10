From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i64], i64)%ctype :=
  fun F =>
HoareFun ([i64], i64)%ctype
  (fun n =>
  (“ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  emp))
  (fun n retval =>
  (“ (Spec n retval ) ”
  &&  emp))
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
forall (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)),
  ((( &( "m" ) )) # Int  |->_)
  **  (Int64Array.undef_full ( &( "ex" ) ) 40 )
  **  (Int64Array.undef_full ( &( "pr" ) ) 40 )
  **  ((( &( "n" ) )) # Int64  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  (Int64Array.undef_full ( &( "ex" ) ) 40 )
  **  (Int64Array.undef_full ( &( "pr" ) ) 40 )
  **  ((( &( "n" ) )) # Int64  |-> n)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (2 <= d)) (PreH6 : (d <= n)) (PreH7 : ((d * d ) <= 1000000000000000000)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (FactorScan n n_2 d ps es )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((d * d ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (d * d )) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((d * d ) <= n_2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((d * d ) <= 1000000000000000000)) (PreH9 : (0 <= m)) (PreH10 : (m <= 29)) (PreH11 : (((@Zlength Z) (ps)) = m)) (PreH12 : (((@Zlength Z) (es)) = m)) (PreH13 : (FactorScan n n_2 d ps es )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((n_2 <> (INT64_MIN)) \/ (d <> (-1))) ”
  &&  “ (d <> 0) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((d * d ) <= n_2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((d * d ) <= 1000000000000000000)) (PreH9 : (0 <= m)) (PreH10 : (m <= 29)) (PreH11 : (((@Zlength Z) (ps)) = m)) (PreH12 : (((@Zlength Z) (es)) = m)) (PreH13 : (FactorScan n n_2 d ps es )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : ((d * d ) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (2 <= d)) (PreH6 : (d <= n)) (PreH7 : (0 <= m)) (PreH8 : (m <= 29)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (ExtractionScale n_2 d e )) (PreH12 : (FactorExtract n n_2 d ps es e )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  “ ((n_2 <> (INT64_MIN)) \/ (d <> (-1))) ”
  &&  “ (d <> 0) ”
.

Definition solver_safety_wit_8 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (2 <= d)) (PreH6 : (d <= n)) (PreH7 : (0 <= m)) (PreH8 : (m <= 29)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (ExtractionScale n_2 d e )) (PreH12 : (FactorExtract n n_2 d ps es e )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_9 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  “ ((n_2 <> (INT64_MIN)) \/ (d <> (-1))) ”
  &&  “ (d <> 0) ”
.

Definition solver_safety_wit_10 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int64  |-> (n_2 ÷ d ))
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  “ (((Znth (m - 0 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (m - 0 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) 0) + 1 )) ”
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int64  |-> (n_2 ÷ d ))
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  “ (((Znth (m - 0 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (m - 0 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) 0) + 1 )) ”
).

Definition solver_safety_wit_10_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int64  |-> (n_2 ÷ d ))
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  “ (((Znth (m - 0 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_10_split_goal_2 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int64  |-> (n_2 ÷ d ))
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  “ ((INT64_MIN) <= ((Znth (m - 0 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) 0) + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int64  |-> (n_2 ÷ d ))
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  “ ((m + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  “ ((d + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (d + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> (m + 1 ))
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((d + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (d + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((d * d ) > n_2)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((d * d ) <= 1000000000000000000)) (PreH9 : (0 <= m)) (PreH10 : (m <= 29)) (PreH11 : (((@Zlength Z) (ps)) = m)) (PreH12 : (((@Zlength Z) (es)) = m)) (PreH13 : (FactorScan n n_2 d ps es )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (n_2 > 1)) (PreH2 : ((d * d ) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (n_2) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (n_2 > 1)) (PreH2 : ((d * d ) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (1) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (n_2) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ ((m + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (n_2 > 1)) (PreH2 : ((d * d ) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (1) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (n_2) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (((@Zlength Z) (ps)) = m)) (PreH8 : (((@Zlength Z) (es)) = m)) (PreH9 : (PrimeFactorization n ps es )),
  ((( &( "maxe" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_23 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (((@Zlength Z) (ps)) = m)) (PreH8 : (((@Zlength Z) (es)) = m)) (PreH9 : (PrimeFactorization n ps es )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "maxe" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_24 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe )) (PreH13 : (PrimeFactorization n ps es )),
  ((( &( "total" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_25 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : ((Znth (i - 0 ) es 0) > maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe )) (PreH14 : (PrimeFactorization n ps es )),
  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxe" ) )) # Int64  |-> (Znth (i - 0 ) es 0))
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_26 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : ((Znth (i - 0 ) es 0) > maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe )) (PreH14 : (PrimeFactorization n ps es )),
  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxe" ) )) # Int64  |-> (Znth (i - 0 ) es 0))
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_27 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : ((Znth (i - 0 ) es 0) <= maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe )) (PreH14 : (PrimeFactorization n ps es )),
  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_28 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : ((Znth (i - 0 ) es 0) <= maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe )) (PreH14 : (PrimeFactorization n ps es )),
  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_29 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe )) (PreH13 : (PrimeFactorization n ps es )),
  ((( &( "k" ) )) # Int64  |->_)
  **  ((( &( "total" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_30 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (total: Z)  (PreH1 : (k <= maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1 ))) (PreH14 : (MaximumExponent es maxe )) (PreH15 : (LayerOptimalityCertificate n ps es maxe )) (PreH16 : (LayerSumPrefix n ps es maxe k total )),
  ((( &( "prod" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_31 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (total: Z)  (PreH1 : (k <= maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1 ))) (PreH14 : (MaximumExponent es maxe )) (PreH15 : (LayerOptimalityCertificate n ps es maxe )) (PreH16 : (LayerSumPrefix n ps es maxe k total )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "prod" ) )) # Int64  |-> 1)
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_32 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : ((Znth (i - 0 ) es 0) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe )) (PreH18 : (LayerOptimalityCertificate n ps es maxe )) (PreH19 : (LayerSumPrefix n ps es maxe k total )) (PreH20 : (LayerProductPrefix n ps es k i prod_2 )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "prod" ) )) # Int64  |-> prod_2)
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((prod_2 * (Znth (i - 0 ) ps 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (prod_2 * (Znth (i - 0 ) ps 0) )) ”
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : ((Znth (i - 0 ) es 0) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe )) (PreH18 : (LayerOptimalityCertificate n ps es maxe )) (PreH19 : (LayerSumPrefix n ps es maxe k total )) (PreH20 : (LayerProductPrefix n ps es k i prod_2 )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "prod" ) )) # Int64  |-> prod_2)
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((prod_2 * (Znth (i - 0 ) ps 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (prod_2 * (Znth (i - 0 ) ps 0) )) ”
).

Definition solver_safety_wit_32_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : ((Znth (i - 0 ) es 0) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe )) (PreH18 : (LayerOptimalityCertificate n ps es maxe )) (PreH19 : (LayerSumPrefix n ps es maxe k total )) (PreH20 : (LayerProductPrefix n ps es k i prod_2 )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "prod" ) )) # Int64  |-> prod_2)
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((prod_2 * (Znth (i - 0 ) ps 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_32_split_goal_2 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : ((Znth (i - 0 ) es 0) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe )) (PreH18 : (LayerOptimalityCertificate n ps es maxe )) (PreH19 : (LayerSumPrefix n ps es maxe k total )) (PreH20 : (LayerProductPrefix n ps es k i prod_2 )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "prod" ) )) # Int64  |-> prod_2)
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((INT64_MIN) <= (prod_2 * (Znth (i - 0 ) ps 0) )) ”
.

Definition solver_safety_wit_33 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe )) (PreH17 : (LayerOptimalityCertificate n ps es maxe )) (PreH18 : (LayerSumPrefix n ps es maxe k total )) (PreH19 : (LayerProductPrefix n ps es k i prod_2 )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "prod" ) )) # Int64  |-> prod_2)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((total + prod_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + prod_2 )) ”
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe )) (PreH17 : (LayerOptimalityCertificate n ps es maxe )) (PreH18 : (LayerSumPrefix n ps es maxe k total )) (PreH19 : (LayerProductPrefix n ps es k i prod_2 )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "prod" ) )) # Int64  |-> prod_2)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((total + prod_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + prod_2 )) ”
).

Definition solver_safety_wit_33_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe )) (PreH17 : (LayerOptimalityCertificate n ps es maxe )) (PreH18 : (LayerSumPrefix n ps es maxe k total )) (PreH19 : (LayerProductPrefix n ps es k i prod_2 )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "prod" ) )) # Int64  |-> prod_2)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((total + prod_2 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_33_split_goal_2 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe )) (PreH17 : (LayerOptimalityCertificate n ps es maxe )) (PreH18 : (LayerSumPrefix n ps es maxe k total )) (PreH19 : (LayerProductPrefix n ps es k i prod_2 )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "prod" ) )) # Int64  |-> prod_2)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((INT64_MIN) <= (total + prod_2 )) ”
.

Definition solver_safety_wit_34 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : ((Znth (i - 0 ) es 0) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe )) (PreH18 : (LayerOptimalityCertificate n ps es maxe )) (PreH19 : (LayerSumPrefix n ps es maxe k total )) (PreH20 : (LayerProductPrefix n ps es k i prod_2 )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "prod" ) )) # Int64  |-> (prod_2 * (Znth (i - 0 ) ps 0) ))
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_35 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : ((Znth (i - 0 ) es 0) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe )) (PreH18 : (LayerOptimalityCertificate n ps es maxe )) (PreH19 : (LayerSumPrefix n ps es maxe k total )) (PreH20 : (LayerProductPrefix n ps es k i prod_2 )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "prod" ) )) # Int64  |-> (prod_2 * (Znth (i - 0 ) ps 0) ))
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_36 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : ((Znth (i - 0 ) es 0) < k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe )) (PreH18 : (LayerOptimalityCertificate n ps es maxe )) (PreH19 : (LayerSumPrefix n ps es maxe k total )) (PreH20 : (LayerProductPrefix n ps es k i prod_2 )),
  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "prod" ) )) # Int64  |-> prod_2)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_37 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : ((Znth (i - 0 ) es 0) < k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe )) (PreH18 : (LayerOptimalityCertificate n ps es maxe )) (PreH19 : (LayerSumPrefix n ps es maxe k total )) (PreH20 : (LayerProductPrefix n ps es k i prod_2 )),
  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "prod" ) )) # Int64  |-> prod_2)
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_38 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe )) (PreH17 : (LayerOptimalityCertificate n ps es maxe )) (PreH18 : (LayerSumPrefix n ps es maxe k total )) (PreH19 : (LayerProductPrefix n ps es k i prod_2 )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "total" ) )) # Int64  |-> (total + prod_2 ))
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((k + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_39 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe )) (PreH17 : (LayerOptimalityCertificate n ps es maxe )) (PreH18 : (LayerSumPrefix n ps es maxe k total )) (PreH19 : (LayerProductPrefix n ps es k i prod_2 )),
  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "maxe" ) )) # Int64  |-> maxe)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "total" ) )) # Int64  |-> (total + prod_2 ))
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)),
  (Int64Array.undef_full ( &( "ex" ) ) 40 )
  **  (Int64Array.undef_full ( &( "pr" ) ) 40 )
|--
  EX (ps: (@list Z))  (es: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= n) ”
  &&  “ ((2 * 2 ) <= 1000000000000000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 29) ”
  &&  “ (((@Zlength Z) (ps)) = 0) ”
  &&  “ (((@Zlength Z) (es)) = 0) ”
  &&  “ (FactorScan n n 2 ps es ) ”
  &&  (Int64Array.seg ( &( "pr" ) ) 0 0 ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) 0 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 0 es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) 0 40 )
) \/
(
forall (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)),
  TT && emp 
|--
  “ (FactorScan n n 2 (@nil Z) (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)),
  (FactorScan n n 2 (@nil Z) (@nil Z) )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_2 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : ((d * d ) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z))  (e: Z) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= n) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 29) ”
  &&  “ (((@Zlength Z) (ps_2)) = m) ”
  &&  “ (((@Zlength Z) (es_2)) = m) ”
  &&  “ (ExtractionScale n_2 d e ) ”
  &&  “ (FactorExtract n n_2 d ps_2 es_2 e ) ”
  &&  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps_2) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es_2) (((@cons Z) (e) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : ((d * d ) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  TT && emp 
|--
  “ (FactorExtract n n_2 d ps es 0 ) ”
  &&  “ (ExtractionScale n_2 d 0 ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : ((d * d ) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (FactorExtract n n_2 d ps es 0 )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : ((d * d ) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (ExtractionScale n_2 d 0 )
.

Definition solver_entail_wit_3 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  (Int64Array.full ( &( "ex" ) ) (m + 1 ) ((@replace_Znth Z) (m) (((Znth (m - 0 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) 0) + 1 )) (((@app Z) (es) (((@cons Z) (e) ((@nil Z))))))) )
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z))  (e_2: Z) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= (n_2 ÷ d )) ”
  &&  “ ((n_2 ÷ d ) <= n) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= n) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 29) ”
  &&  “ (((@Zlength Z) (ps_2)) = m) ”
  &&  “ (((@Zlength Z) (es_2)) = m) ”
  &&  “ (ExtractionScale (n_2 ÷ d ) d e_2 ) ”
  &&  “ (FactorExtract n (n_2 ÷ d ) d ps_2 es_2 e_2 ) ”
  &&  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps_2) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es_2) (((@cons Z) (e_2) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  (Int64Array.full ( &( "ex" ) ) (m + 1 ) ((@replace_Znth Z) (m) (((Znth (m - 0 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) 0) + 1 )) (((@app Z) (es) (((@cons Z) (e) ((@nil Z))))))) )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z))  (e_2: Z) ,
  “ (((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) = ((@app Z) (ps_2) (((@cons Z) (d) ((@nil Z)))))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= (n_2 ÷ d )) ”
  &&  “ ((n_2 ÷ d ) <= n) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= n) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 29) ”
  &&  “ (((@Zlength Z) (ps_2)) = m) ”
  &&  “ (((@Zlength Z) (es_2)) = m) ”
  &&  “ (ExtractionScale (n_2 ÷ d ) d e_2 ) ”
  &&  “ (FactorExtract n (n_2 ÷ d ) d ps_2 es_2 e_2 ) ”
  &&  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es_2) (((@cons Z) (e_2) ((@nil Z))))) )
).

Definition solver_entail_wit_4_1 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (2 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= n) ”
  &&  “ (((d + 1 ) * (d + 1 ) ) <= 1000000000000000000) ”
  &&  “ (0 <= (m + 1 )) ”
  &&  “ ((m + 1 ) <= 29) ”
  &&  “ (((@Zlength Z) (ps_2)) = (m + 1 )) ”
  &&  “ (((@Zlength Z) (es_2)) = (m + 1 )) ”
  &&  “ (FactorScan n n_2 (d + 1 ) ps_2 es_2 ) ”
  &&  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ps_2 )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) es_2 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  TT && emp 
|--
  “ (FactorScan n n_2 (d + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (es) (((@cons Z) (e) ((@nil Z))))))) = (m + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))))) = (m + 1 )) ”
  &&  “ ((m + 1 ) <= 29) ”
  &&  “ (((d + 1 ) * (d + 1 ) ) <= 1000000000000000000) ”
  &&  “ ((d + 1 ) <= n) ”
  &&  emp
).

Definition solver_entail_wit_4_1_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  (FactorScan n n_2 (d + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
.

Definition solver_entail_wit_4_1_split_goal_2 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  (((@Zlength Z) (((@app Z) (es) (((@cons Z) (e) ((@nil Z))))))) = (m + 1 ))
.

Definition solver_entail_wit_4_1_split_goal_3 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  (((@Zlength Z) (((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))))) = (m + 1 ))
.

Definition solver_entail_wit_4_1_split_goal_4 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  ((m + 1 ) <= 29)
.

Definition solver_entail_wit_4_1_split_goal_5 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  (((d + 1 ) * (d + 1 ) ) <= 1000000000000000000)
.

Definition solver_entail_wit_4_1_split_goal_6 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  ((d + 1 ) <= n)
.

Definition solver_entail_wit_4_2 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (2 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= n) ”
  &&  “ (((d + 1 ) * (d + 1 ) ) <= 1000000000000000000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 29) ”
  &&  “ (((@Zlength Z) (ps_2)) = m) ”
  &&  “ (((@Zlength Z) (es_2)) = m) ”
  &&  “ (FactorScan n n_2 (d + 1 ) ps_2 es_2 ) ”
  &&  (Int64Array.seg ( &( "pr" ) ) 0 m ps_2 )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es_2 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  TT && emp 
|--
  “ (FactorScan n n_2 (d + 1 ) ps es ) ”
  &&  “ (((d + 1 ) * (d + 1 ) ) <= 1000000000000000000) ”
  &&  emp
).

Definition solver_entail_wit_4_2_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (FactorScan n n_2 (d + 1 ) ps es )
.

Definition solver_entail_wit_4_2_split_goal_2 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (((d + 1 ) * (d + 1 ) ) <= 1000000000000000000)
.

Definition solver_entail_wit_5_1 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (n_2 > 1)) (PreH2 : ((d * d ) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (1) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (n_2) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= (m + 1 )) ”
  &&  “ ((m + 1 ) <= 30) ”
  &&  “ (((@Zlength Z) (ps_2)) = (m + 1 )) ”
  &&  “ (((@Zlength Z) (es_2)) = (m + 1 )) ”
  &&  “ (PrimeFactorization n ps_2 es_2 ) ”
  &&  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ps_2 )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) es_2 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (n_2 > 1)) (PreH2 : ((d * d ) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  TT && emp 
|--
  “ (PrimeFactorization n ((@app Z) (ps) (((@cons Z) (n_2) ((@nil Z))))) ((@app Z) (es) (((@cons Z) (1) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (es) (((@cons Z) (1) ((@nil Z))))))) = (m + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (ps) (((@cons Z) (n_2) ((@nil Z))))))) = (m + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_5_1_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (n_2 > 1)) (PreH2 : ((d * d ) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (PrimeFactorization n ((@app Z) (ps) (((@cons Z) (n_2) ((@nil Z))))) ((@app Z) (es) (((@cons Z) (1) ((@nil Z))))) )
.

Definition solver_entail_wit_5_1_split_goal_2 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (n_2 > 1)) (PreH2 : ((d * d ) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (((@Zlength Z) (((@app Z) (es) (((@cons Z) (1) ((@nil Z))))))) = (m + 1 ))
.

Definition solver_entail_wit_5_1_split_goal_3 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (n_2 > 1)) (PreH2 : ((d * d ) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (((@Zlength Z) (((@app Z) (ps) (((@cons Z) (n_2) ((@nil Z))))))) = (m + 1 ))
.

Definition solver_entail_wit_5_2 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (n_2 <= 1)) (PreH2 : ((d * d ) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (((@Zlength Z) (ps_2)) = m) ”
  &&  “ (((@Zlength Z) (es_2)) = m) ”
  &&  “ (PrimeFactorization n ps_2 es_2 ) ”
  &&  (Int64Array.seg ( &( "pr" ) ) 0 m ps_2 )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es_2 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (n_2 <= 1)) (PreH2 : ((d * d ) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  TT && emp 
|--
  “ (PrimeFactorization n ps es ) ”
  &&  “ (1 <= m) ”
  &&  emp
).

Definition solver_entail_wit_5_2_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (n_2 <= 1)) (PreH2 : ((d * d ) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (PrimeFactorization n ps es )
.

Definition solver_entail_wit_5_2_split_goal_2 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (n_2 <= 1)) (PreH2 : ((d * d ) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (1 <= m)
.

Definition solver_entail_wit_6 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (((@Zlength Z) (ps)) = m)) (PreH8 : (((@Zlength Z) (es)) = m)) (PreH9 : (PrimeFactorization n ps es )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (((@Zlength Z) (ps_2)) = m) ”
  &&  “ (((@Zlength Z) (es_2)) = m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (PrefixMaximum es_2 0 0 ) ”
  &&  “ (PrimeFactorization n ps_2 es_2 ) ”
  &&  (Int64Array.seg ( &( "pr" ) ) 0 m ps_2 )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es_2 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (((@Zlength Z) (ps)) = m)) (PreH8 : (((@Zlength Z) (es)) = m)) (PreH9 : (PrimeFactorization n ps es )),
  TT && emp 
|--
  “ (PrefixMaximum es 0 0 ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (((@Zlength Z) (ps)) = m)) (PreH8 : (((@Zlength Z) (es)) = m)) (PreH9 : (PrimeFactorization n ps es )),
  (PrefixMaximum es 0 0 )
.

Definition solver_entail_wit_7_1 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : ((Znth (i - 0 ) es 0) > maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe )) (PreH14 : (PrimeFactorization n ps es )),
  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (((@Zlength Z) (ps_2)) = m) ”
  &&  “ (((@Zlength Z) (es_2)) = m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (PrefixMaximum es_2 (i + 1 ) (Znth (i - 0 ) es 0) ) ”
  &&  “ (PrimeFactorization n ps_2 es_2 ) ”
  &&  (Int64Array.seg ( &( "pr" ) ) 0 m ps_2 )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es_2 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : ((Znth (i - 0 ) es 0) > maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe )) (PreH14 : (PrimeFactorization n ps es )),
  TT && emp 
|--
  “ (PrefixMaximum es (i + 1 ) (Znth (i - 0 ) es 0) ) ”
  &&  emp
).

Definition solver_entail_wit_7_1_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : ((Znth (i - 0 ) es 0) > maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe )) (PreH14 : (PrimeFactorization n ps es )),
  (PrefixMaximum es (i + 1 ) (Znth (i - 0 ) es 0) )
.

Definition solver_entail_wit_7_2 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : ((Znth (i - 0 ) es 0) <= maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe )) (PreH14 : (PrimeFactorization n ps es )),
  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (((@Zlength Z) (ps_2)) = m) ”
  &&  “ (((@Zlength Z) (es_2)) = m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (PrefixMaximum es_2 (i + 1 ) maxe ) ”
  &&  “ (PrimeFactorization n ps_2 es_2 ) ”
  &&  (Int64Array.seg ( &( "pr" ) ) 0 m ps_2 )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es_2 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : ((Znth (i - 0 ) es 0) <= maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe )) (PreH14 : (PrimeFactorization n ps es )),
  TT && emp 
|--
  “ (PrefixMaximum es (i + 1 ) maxe ) ”
  &&  emp
).

Definition solver_entail_wit_7_2_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : ((Znth (i - 0 ) es 0) <= maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe )) (PreH14 : (PrimeFactorization n ps es )),
  (PrefixMaximum es (i + 1 ) maxe )
.

Definition solver_entail_wit_8 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe )) (PreH13 : (PrimeFactorization n ps es )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (((@Zlength Z) (ps_2)) = m) ”
  &&  “ (((@Zlength Z) (es_2)) = m) ”
  &&  “ (1 <= maxe) ”
  &&  “ (maxe <= 30) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (maxe + 1 )) ”
  &&  “ (MaximumExponent es_2 maxe ) ”
  &&  “ (LayerOptimalityCertificate n ps_2 es_2 maxe ) ”
  &&  “ (LayerSumPrefix n ps_2 es_2 maxe 1 0 ) ”
  &&  (Int64Array.seg ( &( "pr" ) ) 0 m ps_2 )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es_2 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe )) (PreH13 : (PrimeFactorization n ps es )),
  TT && emp 
|--
  “ (LayerSumPrefix n ps es maxe 1 0 ) ”
  &&  “ (LayerOptimalityCertificate n ps es maxe ) ”
  &&  “ (MaximumExponent es maxe ) ”
  &&  “ (1 <= (maxe + 1 )) ”
  &&  “ (maxe <= 30) ”
  &&  “ (1 <= maxe) ”
  &&  emp
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe )) (PreH13 : (PrimeFactorization n ps es )),
  (LayerSumPrefix n ps es maxe 1 0 )
.

Definition solver_entail_wit_8_split_goal_2 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe )) (PreH13 : (PrimeFactorization n ps es )),
  (LayerOptimalityCertificate n ps es maxe )
.

Definition solver_entail_wit_8_split_goal_3 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe )) (PreH13 : (PrimeFactorization n ps es )),
  (MaximumExponent es maxe )
.

Definition solver_entail_wit_8_split_goal_4 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe )) (PreH13 : (PrimeFactorization n ps es )),
  (1 <= (maxe + 1 ))
.

Definition solver_entail_wit_8_split_goal_5 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe )) (PreH13 : (PrimeFactorization n ps es )),
  (maxe <= 30)
.

Definition solver_entail_wit_8_split_goal_6 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe )) (PreH13 : (PrimeFactorization n ps es )),
  (1 <= maxe)
.

Definition solver_entail_wit_9 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (total: Z)  (PreH1 : (k <= maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1 ))) (PreH14 : (MaximumExponent es maxe )) (PreH15 : (LayerOptimalityCertificate n ps es maxe )) (PreH16 : (LayerSumPrefix n ps es maxe k total )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (((@Zlength Z) (ps_2)) = m) ”
  &&  “ (((@Zlength Z) (es_2)) = m) ”
  &&  “ (1 <= maxe) ”
  &&  “ (maxe <= 30) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= maxe) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (MaximumExponent es_2 maxe ) ”
  &&  “ (LayerOptimalityCertificate n ps_2 es_2 maxe ) ”
  &&  “ (LayerSumPrefix n ps_2 es_2 maxe k total ) ”
  &&  “ (LayerProductPrefix n ps_2 es_2 k 0 1 ) ”
  &&  (Int64Array.seg ( &( "pr" ) ) 0 m ps_2 )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es_2 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (total: Z)  (PreH1 : (k <= maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1 ))) (PreH14 : (MaximumExponent es maxe )) (PreH15 : (LayerOptimalityCertificate n ps es maxe )) (PreH16 : (LayerSumPrefix n ps es maxe k total )),
  TT && emp 
|--
  “ (LayerProductPrefix n ps es k 0 1 ) ”
  &&  emp
).

Definition solver_entail_wit_9_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (total: Z)  (PreH1 : (k <= maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1 ))) (PreH14 : (MaximumExponent es maxe )) (PreH15 : (LayerOptimalityCertificate n ps es maxe )) (PreH16 : (LayerSumPrefix n ps es maxe k total )),
  (LayerProductPrefix n ps es k 0 1 )
.

Definition solver_entail_wit_10_1 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : ((Znth (i - 0 ) es 0) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe )) (PreH18 : (LayerOptimalityCertificate n ps es maxe )) (PreH19 : (LayerSumPrefix n ps es maxe k total )) (PreH20 : (LayerProductPrefix n ps es k i prod_2 )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (((@Zlength Z) (ps_2)) = m) ”
  &&  “ (((@Zlength Z) (es_2)) = m) ”
  &&  “ (1 <= maxe) ”
  &&  “ (maxe <= 30) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= maxe) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (MaximumExponent es_2 maxe ) ”
  &&  “ (LayerOptimalityCertificate n ps_2 es_2 maxe ) ”
  &&  “ (LayerSumPrefix n ps_2 es_2 maxe k total ) ”
  &&  “ (LayerProductPrefix n ps_2 es_2 k (i + 1 ) (prod_2 * (Znth (i - 0 ) ps 0) ) ) ”
  &&  (Int64Array.seg ( &( "pr" ) ) 0 m ps_2 )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es_2 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : ((Znth (i - 0 ) es 0) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe )) (PreH18 : (LayerOptimalityCertificate n ps es maxe )) (PreH19 : (LayerSumPrefix n ps es maxe k total )) (PreH20 : (LayerProductPrefix n ps es k i prod_2 )),
  TT && emp 
|--
  “ (LayerProductPrefix n ps es k (i + 1 ) (prod_2 * (Znth (i - 0 ) ps 0) ) ) ”
  &&  emp
).

Definition solver_entail_wit_10_1_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : ((Znth (i - 0 ) es 0) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe )) (PreH18 : (LayerOptimalityCertificate n ps es maxe )) (PreH19 : (LayerSumPrefix n ps es maxe k total )) (PreH20 : (LayerProductPrefix n ps es k i prod_2 )),
  (LayerProductPrefix n ps es k (i + 1 ) (prod_2 * (Znth (i - 0 ) ps 0) ) )
.

Definition solver_entail_wit_10_2 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : ((Znth (i - 0 ) es 0) < k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe )) (PreH18 : (LayerOptimalityCertificate n ps es maxe )) (PreH19 : (LayerSumPrefix n ps es maxe k total )) (PreH20 : (LayerProductPrefix n ps es k i prod_2 )),
  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (((@Zlength Z) (ps_2)) = m) ”
  &&  “ (((@Zlength Z) (es_2)) = m) ”
  &&  “ (1 <= maxe) ”
  &&  “ (maxe <= 30) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= maxe) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (MaximumExponent es_2 maxe ) ”
  &&  “ (LayerOptimalityCertificate n ps_2 es_2 maxe ) ”
  &&  “ (LayerSumPrefix n ps_2 es_2 maxe k total ) ”
  &&  “ (LayerProductPrefix n ps_2 es_2 k (i + 1 ) prod_2 ) ”
  &&  (Int64Array.seg ( &( "pr" ) ) 0 m ps_2 )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es_2 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : ((Znth (i - 0 ) es 0) < k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe )) (PreH18 : (LayerOptimalityCertificate n ps es maxe )) (PreH19 : (LayerSumPrefix n ps es maxe k total )) (PreH20 : (LayerProductPrefix n ps es k i prod_2 )),
  TT && emp 
|--
  “ (LayerProductPrefix n ps es k (i + 1 ) prod_2 ) ”
  &&  emp
).

Definition solver_entail_wit_10_2_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : ((Znth (i - 0 ) es 0) < k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe )) (PreH18 : (LayerOptimalityCertificate n ps es maxe )) (PreH19 : (LayerSumPrefix n ps es maxe k total )) (PreH20 : (LayerProductPrefix n ps es k i prod_2 )),
  (LayerProductPrefix n ps es k (i + 1 ) prod_2 )
.

Definition solver_entail_wit_11 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe )) (PreH17 : (LayerOptimalityCertificate n ps es maxe )) (PreH18 : (LayerSumPrefix n ps es maxe k total )) (PreH19 : (LayerProductPrefix n ps es k i prod_2 )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (((@Zlength Z) (ps_2)) = m) ”
  &&  “ (((@Zlength Z) (es_2)) = m) ”
  &&  “ (1 <= maxe) ”
  &&  “ (maxe <= 30) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (maxe + 1 )) ”
  &&  “ (MaximumExponent es_2 maxe ) ”
  &&  “ (LayerOptimalityCertificate n ps_2 es_2 maxe ) ”
  &&  “ (LayerSumPrefix n ps_2 es_2 maxe (k + 1 ) (total + prod_2 ) ) ”
  &&  (Int64Array.seg ( &( "pr" ) ) 0 m ps_2 )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es_2 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe )) (PreH17 : (LayerOptimalityCertificate n ps es maxe )) (PreH18 : (LayerSumPrefix n ps es maxe k total )) (PreH19 : (LayerProductPrefix n ps es k i prod_2 )),
  TT && emp 
|--
  “ (LayerSumPrefix n ps es maxe (k + 1 ) (total + prod_2 ) ) ”
  &&  emp
).

Definition solver_entail_wit_11_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe )) (PreH17 : (LayerOptimalityCertificate n ps es maxe )) (PreH18 : (LayerSumPrefix n ps es maxe k total )) (PreH19 : (LayerProductPrefix n ps es k i prod_2 )),
  (LayerSumPrefix n ps es maxe (k + 1 ) (total + prod_2 ) )
.

Definition solver_entail_wit_12 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (total: Z)  (PreH1 : (k > maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1 ))) (PreH14 : (MaximumExponent es maxe )) (PreH15 : (LayerOptimalityCertificate n ps es maxe )) (PreH16 : (LayerSumPrefix n ps es maxe k total )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z)) ,
  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (((@Zlength Z) (ps_2)) = m) ”
  &&  “ (((@Zlength Z) (es_2)) = m) ”
  &&  “ (1 <= maxe) ”
  &&  “ (maxe <= 30) ”
  &&  “ (MaximumExponent es_2 maxe ) ”
  &&  “ (LayerOptimalityCertificate n ps_2 es_2 maxe ) ”
  &&  “ (LayerSumPrefix n ps_2 es_2 maxe (maxe + 1 ) total ) ”
  &&  “ (FactorizationAnswer n ps_2 es_2 total ) ”
  &&  (Int64Array.undef_full ( &( "pr" ) ) 40 )
  **  (Int64Array.undef_full ( &( "ex" ) ) 40 )
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (total: Z)  (PreH1 : (k > maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1 ))) (PreH14 : (MaximumExponent es maxe )) (PreH15 : (LayerOptimalityCertificate n ps es maxe )) (PreH16 : (LayerSumPrefix n ps es maxe k total )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  EX (ps_2: (@list Z))  (es_2: (@list Z)) ,
  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (((@Zlength Z) (ps_2)) = m) ”
  &&  “ (((@Zlength Z) (es_2)) = m) ”
  &&  “ (1 <= maxe) ”
  &&  “ (maxe <= 30) ”
  &&  “ (MaximumExponent es_2 maxe ) ”
  &&  “ (LayerOptimalityCertificate n ps_2 es_2 maxe ) ”
  &&  “ (LayerSumPrefix n ps_2 es_2 maxe (maxe + 1 ) total ) ”
  &&  “ (FactorizationAnswer n ps_2 es_2 total ) ”
  &&  (Int64Array.undef_full ( &( "pr" ) ) 40 )
  **  (Int64Array.undef_full ( &( "ex" ) ) 40 )
).

Definition solver_return_wit_1 :=
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (total: Z)  (PreH1 : (1 <= n_2)) (PreH2 : (n_2 <= n)) (PreH3 : (1 <= m)) (PreH4 : (m <= 30)) (PreH5 : (((@Zlength Z) (ps)) = m)) (PreH6 : (((@Zlength Z) (es)) = m)) (PreH7 : (1 <= maxe)) (PreH8 : (maxe <= 30)) (PreH9 : (MaximumExponent es maxe )) (PreH10 : (LayerOptimalityCertificate n ps es maxe )) (PreH11 : (LayerSumPrefix n ps es maxe (maxe + 1 ) total )) (PreH12 : (FactorizationAnswer n ps es total )),
  TT && emp 
|--
  “ (Spec n total ) ”
  &&  emp
) \/
(
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (total: Z)  (PreH1 : (1 <= n_2)) (PreH2 : (n_2 <= n)) (PreH3 : (1 <= m)) (PreH4 : (m <= 30)) (PreH5 : (((@Zlength Z) (ps)) = m)) (PreH6 : (((@Zlength Z) (es)) = m)) (PreH7 : (1 <= maxe)) (PreH8 : (maxe <= 30)) (PreH9 : (MaximumExponent es maxe )) (PreH10 : (LayerOptimalityCertificate n ps es maxe )) (PreH11 : (LayerSumPrefix n ps es maxe (maxe + 1 ) total )) (PreH12 : (FactorizationAnswer n ps es total )),
  TT && emp 
|--
  “ (Spec n total ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (total: Z)  (PreH1 : (1 <= n_2)) (PreH2 : (n_2 <= n)) (PreH3 : (1 <= m)) (PreH4 : (m <= 30)) (PreH5 : (((@Zlength Z) (ps)) = m)) (PreH6 : (((@Zlength Z) (es)) = m)) (PreH7 : (1 <= maxe)) (PreH8 : (maxe <= 30)) (PreH9 : (MaximumExponent es maxe )) (PreH10 : (LayerOptimalityCertificate n ps es maxe )) (PreH11 : (LayerSumPrefix n ps es maxe (maxe + 1 ) total )) (PreH12 : (FactorizationAnswer n ps es total )),
  (Spec n total )
.

Definition solver_partial_solve_wit_1 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : ((d * d ) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((n_2 % ( d ) ) = 0) ”
  &&  “ ((d * d ) <= n_2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= n) ”
  &&  “ ((d * d ) <= 1000000000000000000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 29) ”
  &&  “ (((@Zlength Z) (ps)) = m) ”
  &&  “ (((@Zlength Z) (es)) = m) ”
  &&  “ (FactorScan n n_2 d ps es ) ”
  &&  (((( &( "pr" ) ) + (m * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
.

Definition solver_partial_solve_wit_2 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : ((d * d ) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((n_2 % ( d ) ) = 0) ”
  &&  “ ((d * d ) <= n_2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= n) ”
  &&  “ ((d * d ) <= 1000000000000000000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 29) ”
  &&  “ (((@Zlength Z) (ps)) = m) ”
  &&  “ (((@Zlength Z) (es)) = m) ”
  &&  “ (FactorScan n n_2 d ps es ) ”
  &&  (((( &( "ex" ) ) + (m * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
.

Definition solver_partial_solve_wit_3 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  “ ((n_2 % ( d ) ) = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= n) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 29) ”
  &&  “ (((@Zlength Z) (ps)) = m) ”
  &&  “ (((@Zlength Z) (es)) = m) ”
  &&  “ (ExtractionScale n_2 d e ) ”
  &&  “ (FactorExtract n n_2 d ps es e ) ”
  &&  (((( &( "ex" ) ) + (m * sizeof(INT64)))) # Int64  |-> (Znth (m - 0 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) 0))
  **  (Int64Array.missing_i ( &( "ex" ) ) m 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
.

Definition solver_partial_solve_wit_4 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (e: Z) (n_2: Z) (d: Z) (m: Z)  (PreH1 : ((n_2 % ( d ) ) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : (0 <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Z) (ps)) = m)) (PreH11 : (((@Zlength Z) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e )) (PreH13 : (FactorExtract n n_2 d ps es e )),
  (Int64Array.seg ( &( "ex" ) ) 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
|--
  “ ((n_2 % ( d ) ) = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= n) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 29) ”
  &&  “ (((@Zlength Z) (ps)) = m) ”
  &&  “ (((@Zlength Z) (es)) = m) ”
  &&  “ (ExtractionScale n_2 d e ) ”
  &&  “ (FactorExtract n n_2 d ps es e ) ”
  &&  (((( &( "ex" ) ) + (m * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i ( &( "ex" ) ) m 0 (m + 1 ) ((@app Z) (es) (((@cons Z) (e) ((@nil Z))))) )
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (d) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
.

Definition solver_partial_solve_wit_5 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (n_2 > 1)) (PreH2 : ((d * d ) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (n_2 > 1) ”
  &&  “ ((d * d ) > n_2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= n) ”
  &&  “ ((d * d ) <= 1000000000000000000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 29) ”
  &&  “ (((@Zlength Z) (ps)) = m) ”
  &&  “ (((@Zlength Z) (es)) = m) ”
  &&  “ (FactorScan n n_2 d ps es ) ”
  &&  (((( &( "pr" ) ) + (m * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
.

Definition solver_partial_solve_wit_6 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (d: Z) (m: Z)  (PreH1 : (n_2 > 1)) (PreH2 : ((d * d ) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d ) <= 1000000000000000000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Z) (ps)) = m)) (PreH13 : (((@Zlength Z) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es )),
  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (n_2) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (n_2 > 1) ”
  &&  “ ((d * d ) > n_2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= n) ”
  &&  “ ((d * d ) <= 1000000000000000000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 29) ”
  &&  “ (((@Zlength Z) (ps)) = m) ”
  &&  “ (((@Zlength Z) (es)) = m) ”
  &&  “ (FactorScan n n_2 d ps es ) ”
  &&  (((( &( "ex" ) ) + (m * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg ( &( "ex" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "pr" ) ) 0 (m + 1 ) ((@app Z) (ps) (((@cons Z) (n_2) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "pr" ) ) (m + 1 ) 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
.

Definition solver_partial_solve_wit_7 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe )) (PreH13 : (PrimeFactorization n ps es )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (((@Zlength Z) (ps)) = m) ”
  &&  “ (((@Zlength Z) (es)) = m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (PrefixMaximum es i maxe ) ”
  &&  “ (PrimeFactorization n ps es ) ”
  &&  (((( &( "ex" ) ) + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) es 0))
  **  (Int64Array.missing_i ( &( "ex" ) ) i 0 m es )
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
.

Definition solver_partial_solve_wit_8 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (i: Z) (maxe: Z)  (PreH1 : ((Znth (i - 0 ) es 0) > maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe )) (PreH14 : (PrimeFactorization n ps es )),
  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((Znth (i - 0 ) es 0) > maxe) ”
  &&  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (((@Zlength Z) (ps)) = m) ”
  &&  “ (((@Zlength Z) (es)) = m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (PrefixMaximum es i maxe ) ”
  &&  “ (PrimeFactorization n ps es ) ”
  &&  (((( &( "ex" ) ) + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) es 0))
  **  (Int64Array.missing_i ( &( "ex" ) ) i 0 m es )
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
.

Definition solver_partial_solve_wit_9 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Z) (ps)) = m)) (PreH9 : (((@Zlength Z) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : (0 <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe )) (PreH17 : (LayerOptimalityCertificate n ps es maxe )) (PreH18 : (LayerSumPrefix n ps es maxe k total )) (PreH19 : (LayerProductPrefix n ps es k i prod_2 )),
  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (((@Zlength Z) (ps)) = m) ”
  &&  “ (((@Zlength Z) (es)) = m) ”
  &&  “ (1 <= maxe) ”
  &&  “ (maxe <= 30) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= maxe) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (MaximumExponent es maxe ) ”
  &&  “ (LayerOptimalityCertificate n ps es maxe ) ”
  &&  “ (LayerSumPrefix n ps es maxe k total ) ”
  &&  “ (LayerProductPrefix n ps es k i prod_2 ) ”
  &&  (((( &( "ex" ) ) + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) es 0))
  **  (Int64Array.missing_i ( &( "ex" ) ) i 0 m es )
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
.

Definition solver_partial_solve_wit_10 :=
forall (n: Z) (ps: (@list Z)) (es: (@list Z)) (n_2: Z) (m: Z) (maxe: Z) (k: Z) (i: Z) (total: Z) (prod_2: Z)  (PreH1 : ((Znth (i - 0 ) es 0) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Z) (ps)) = m)) (PreH10 : (((@Zlength Z) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : (0 <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe )) (PreH18 : (LayerOptimalityCertificate n ps es maxe )) (PreH19 : (LayerSumPrefix n ps es maxe k total )) (PreH20 : (LayerProductPrefix n ps es k i prod_2 )),
  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.seg ( &( "pr" ) ) 0 m ps )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
|--
  “ ((Znth (i - 0 ) es 0) >= k) ”
  &&  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (((@Zlength Z) (ps)) = m) ”
  &&  “ (((@Zlength Z) (es)) = m) ”
  &&  “ (1 <= maxe) ”
  &&  “ (maxe <= 30) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= maxe) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (MaximumExponent es maxe ) ”
  &&  “ (LayerOptimalityCertificate n ps es maxe ) ”
  &&  “ (LayerSumPrefix n ps es maxe k total ) ”
  &&  “ (LayerProductPrefix n ps es k i prod_2 ) ”
  &&  (((( &( "pr" ) ) + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) ps 0))
  **  (Int64Array.missing_i ( &( "pr" ) ) i 0 m ps )
  **  (Int64Array.seg ( &( "ex" ) ) 0 m es )
  **  (Int64Array.undef_seg ( &( "pr" ) ) m 40 )
  **  (Int64Array.undef_seg ( &( "ex" ) ) m 40 )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Axiom proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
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

End VC_Correct.
