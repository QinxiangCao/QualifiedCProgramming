From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.klibc_qsort Require Import sort_uchars_c_program.
From SimpleC.EE.Applications_human.klibc_qsort Require Import sort_uchars_c_program_spec.
Import sort_uchars_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_lib.
Require Import SimpleC.EE.Applications_human.klibc_qsort.sort_uchars_lib.
Local Open Scope sac_scope.

(*----- Function cmp_uchar -----*)

Definition cmp_uchar_safety_wit_1 :=
forall (a: Z) (b: Z) (p: Z) (q: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 255)) (PreH3 : (0 <= b)) (PreH4 : (b <= 255)),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((p) # UChar  |-> a)
  **  ((q) # UChar  |-> b)
|--
  “ ((a - b ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a - b )) ”
.

Definition cmp_uchar_return_wit_1 :=
forall (a: Z) (b: Z) (p: Z) (q: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 255)) (PreH3 : (0 <= b)) (PreH4 : (b <= 255)),
  ((p) # UChar  |-> a)
  **  ((q) # UChar  |-> b)
|--
  “ ((a - b ) = (a - b )) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 255) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 255) ”
  &&  ((p) # UChar  |-> a)
  **  ((q) # UChar  |-> b)
.

(*----- Function sort_uchars -----*)

Definition sort_uchars_safety_wit_1 :=
forall (values: (@list Z)) (base: Z) (count: Z) (rows: (@list (@list Z)))  (PreH1 : (count <= (UINT64_MAX ÷ 10 ))) (PreH2 : (count = ((@Zlength Z) (values)))) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))),
  ((( &( "count" ) )) # UInt64  |-> count)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_uchars_return_wit_1 :=
forall (values: (@list Z)) (base: Z) (count: Z) (result: (@list Z))  (PreH1 : ((@Permutation Z) values result )) (PreH2 : ((@Sorted Z) Z.le result )) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))) (PreH4 : (count = ((@Zlength Z) (values)))) (PreH5 : (count <= (UINT64_MAX ÷ 10 ))),
(  (UCharArray.full base count result )
&&
(FnPtrSpec.cmp_uchar.default))
|--
  EX (result_2: (@list Z)) ,
  “ ((@Permutation Z) values result_2 ) ”
  &&  “ ((@Sorted Z) Z.le result_2 ) ”
  &&  (UCharArray.full base count result_2 )
.

Definition sort_uchars_partial_solve_wit_1 :=
forall (values: (@list Z)) (base: Z) (count: Z)  (PreH1 : (count = ((@Zlength Z) (values)))) (PreH2 : (count <= (UINT64_MAX ÷ 10 ))),
  (UCharArray.full base count values )
|--
  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (count = ((@Zlength Z) (values))) ”
  &&  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  (UCharArray.full base count values )
.

Definition sort_uchars_partial_solve_wit_2_pure :=
(
forall (values: (@list Z)) (base: Z) (count: Z) (rows: (@list (@list Z)))  (PreH1 : (count <= (UINT64_MAX ÷ 10 ))) (PreH2 : (count = ((@Zlength Z) (values)))) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))),
(  ((( &( "count" ) )) # UInt64  |-> count)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
&&
(FnPtrSpec.cmp_uchar.default))
|--
(  “ ((@qsort_total_preorder Z) Z.le ) ”
&&
((@qsort_cmp_spec Z) (qsort_byte_repr) (Z.le) (base) (((@Zlength Z) (values))) (1) (( &( "cmp_uchar" ) ))))
) \/
(
forall (values: (@list Z)) (base: Z) (count: Z) (rows: (@list (@list Z)))  (PreH1 : (count <= UINT64_MAX)) (PreH2 : (count >= 0)) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))) (PreH4 : (count = ((@Zlength Z) (values)))) (PreH5 : (count <= (UINT64_MAX ÷ 10 ))),
(  ((( &( "count" ) )) # UInt64  |-> count)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
&&
(FnPtrSpec.cmp_uchar.default))
|--
(  “ ((@qsort_total_preorder Z) Z.le ) ”
&&
((@qsort_cmp_spec Z) (qsort_byte_repr) (Z.le) (base) (((@Zlength Z) (values))) (1) (( &( "cmp_uchar" ) ))))
).

Definition sort_uchars_partial_solve_wit_2_pure_split_goal_1 :=
forall (values: (@list Z)) (base: Z) (count: Z) (rows: (@list (@list Z)))  (PreH1 : (count <= UINT64_MAX)) (PreH2 : (count >= 0)) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))) (PreH4 : (count = ((@Zlength Z) (values)))) (PreH5 : (count <= (UINT64_MAX ÷ 10 ))),
(  ((( &( "count" ) )) # UInt64  |-> count)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
&&
(FnPtrSpec.cmp_uchar.default))
|--
  “ ((@qsort_total_preorder Z) Z.le ) ”
.

Definition sort_uchars_partial_solve_wit_2_aux :=
forall (values: (@list Z)) (base: Z) (count: Z) (rows: (@list (@list Z)))  (PreH1 : (count <= (UINT64_MAX ÷ 10 ))) (PreH2 : (count = ((@Zlength Z) (values)))) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))),
(  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
&&
(FnPtrSpec.cmp_uchar.default))
|--
(  “ (0 < 1) ”
  &&  “ (count = ((@Zlength Z) (values))) ”
  &&  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((count * 1 ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder Z) Z.le ) ”
  &&  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (count = ((@Zlength Z) (values))) ”
  &&  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
&&
(((@qsort_cmp_spec Z) (qsort_byte_repr) (Z.le) (base) (count) (1) (( &( "cmp_uchar" ) )))
&&
(FnPtrSpec.cmp_uchar.default)))
.

Definition sort_uchars_partial_solve_wit_2 := sort_uchars_partial_solve_wit_2_pure -> sort_uchars_partial_solve_wit_2_aux.

Definition sort_uchars_partial_solve_wit_3 :=
forall (values: (@list Z)) (base: Z) (count: Z) (result: (@list Z)) (sorted_rows: (@list (@list Z)))  (PreH1 : ((@Permutation Z) values result )) (PreH2 : ((@Sorted Z) Z.le result )) (PreH3 : (count <= (UINT64_MAX ÷ 10 ))) (PreH4 : (count = ((@Zlength Z) (values)))) (PreH5 : (count <= (UINT64_MAX ÷ 10 ))),
(  (UCharArray2.full base count 1 sorted_rows )
  **  ((@qsort_reprs Z) qsort_byte_repr result sorted_rows )
&&
(FnPtrSpec.cmp_uchar.default))
|--
(  “ ((@Permutation Z) values result ) ”
  &&  “ ((@Sorted Z) Z.le result ) ”
  &&  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (count = ((@Zlength Z) (values))) ”
  &&  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  (UCharArray2.full base count 1 sorted_rows )
  **  ((@qsort_reprs Z) qsort_byte_repr result sorted_rows )
&&
(FnPtrSpec.cmp_uchar.default))
.

Definition sort_uchars_which_implies_wit_1 :=
(
forall (values: (@list Z)) (count: Z) (base: Z)  (PreH1 : (count <= (UINT64_MAX ÷ 10 ))),
  (UCharArray.full base count values )
|--
  EX (rows: (@list (@list Z))) ,
  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
) \/
(
forall (values: (@list Z)) (count: Z) (base: Z)  (PreH1 : (count <= (UINT64_MAX ÷ 10 ))),
  (UCharArray.full base count values )
|--
  EX (rows: (@list (@list Z))) ,
  “ (count <= (UINT64_MAX ÷ 10 )) ”
  &&  (UCharArray2.full base count 1 rows )
  **  ((@qsort_reprs Z) qsort_byte_repr values rows )
).

Definition sort_uchars_which_implies_wit_2 :=
(
forall (result: (@list Z)) (sorted_rows: (@list (@list Z))) (count: Z) (base: Z) ,
  (UCharArray2.full base count 1 sorted_rows )
  **  ((@qsort_reprs Z) qsort_byte_repr result sorted_rows )
|--
  (UCharArray.full base count result )
) \/
(
forall (result: (@list Z)) (sorted_rows: (@list (@list Z))) (count: Z) (base: Z) ,
  (UCharArray2.full base count 1 sorted_rows )
  **  ((@qsort_reprs Z) qsort_byte_repr result sorted_rows )
|--
  (UCharArray.full base count result )
).

Definition sort_uchars_which_implies_wit_2_split_goal_spatial :=
forall (result: (@list Z)) (sorted_rows: (@list (@list Z))) (count: Z) (base: Z) ,
  (UCharArray2.full base count 1 sorted_rows )
  **  ((@qsort_reprs Z) qsort_byte_repr result sorted_rows )
|--
  (UCharArray.full base count result )
.

Definition qsort_default_entail_pure_bytes {CEnv : CNotation.CEnv} :=
  @SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.Specs.qsort.qsort_default_entail_pure_bytes CEnv.

Module Type VC_Correct.

Include SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.Specs.Spec_Correct.

Axiom proof_of_cmp_uchar_safety_wit_1 : cmp_uchar_safety_wit_1.
Axiom proof_of_cmp_uchar_return_wit_1 : cmp_uchar_return_wit_1.
Axiom proof_of_sort_uchars_safety_wit_1 : sort_uchars_safety_wit_1.
Axiom proof_of_sort_uchars_return_wit_1 : sort_uchars_return_wit_1.
Axiom proof_of_sort_uchars_partial_solve_wit_1 : sort_uchars_partial_solve_wit_1.
Axiom proof_of_sort_uchars_partial_solve_wit_2_pure : sort_uchars_partial_solve_wit_2_pure.
Axiom proof_of_sort_uchars_partial_solve_wit_2 : sort_uchars_partial_solve_wit_2.
Axiom proof_of_sort_uchars_partial_solve_wit_3 : sort_uchars_partial_solve_wit_3.
Axiom proof_of_sort_uchars_which_implies_wit_1 : sort_uchars_which_implies_wit_1.
Axiom proof_of_sort_uchars_which_implies_wit_2 : sort_uchars_which_implies_wit_2.

End VC_Correct.
