From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.klibc_qsort Require Import sort_jobs_c_program.
From SimpleC.EE.Applications_human.klibc_qsort Require Import sort_jobs_c_program_spec.
Import sort_jobs_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_lib.
Require Import SimpleC.EE.Applications_human.klibc_qsort.sort_jobs_lib.
Local Open Scope sac_scope.

(*----- Function cmp_job_priority -----*)

Definition cmp_job_priority_safety_wit_1 :=
forall (a: RecordJob) (b: RecordJob) (p: Z) (q: Z)  (PreH1 : ((a.(Job_priority) ) <= (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) < (b.(Job_priority) ))),
  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((( &( "right" ) )) # UInt  |-> (b.(Job_priority) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
  **  ((( &( "left" ) )) # UInt  |-> (a.(Job_priority) ))
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ ((1 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 - 0 )) ”
.

Definition cmp_job_priority_safety_wit_2 :=
forall (a: RecordJob) (b: RecordJob) (p: Z) (q: Z)  (PreH1 : ((a.(Job_priority) ) > (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) >= (b.(Job_priority) ))),
  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((( &( "right" ) )) # UInt  |-> (b.(Job_priority) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
  **  ((( &( "left" ) )) # UInt  |-> (a.(Job_priority) ))
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ ((0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 1 )) ”
.

Definition cmp_job_priority_safety_wit_3 :=
forall (a: RecordJob) (b: RecordJob) (p: Z) (q: Z)  (PreH1 : ((a.(Job_priority) ) <= (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) >= (b.(Job_priority) ))),
  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((( &( "right" ) )) # UInt  |-> (b.(Job_priority) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
  **  ((( &( "left" ) )) # UInt  |-> (a.(Job_priority) ))
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ ((0 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 0 )) ”
.

Definition cmp_job_priority_safety_wit_4 :=
forall (a: RecordJob) (b: RecordJob) (p: Z) (q: Z)  (PreH1 : ((a.(Job_priority) ) > (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) < (b.(Job_priority) ))),
  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((( &( "right" ) )) # UInt  |-> (b.(Job_priority) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
  **  ((( &( "left" ) )) # UInt  |-> (a.(Job_priority) ))
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ False ”
.

Definition cmp_job_priority_return_wit_1 :=
(
forall (a: RecordJob) (b: RecordJob) (p: Z) (q: Z)  (PreH1 : ((a.(Job_priority) ) <= (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) >= (b.(Job_priority) ))),
  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
|--
  “ ((0 - 0 ) = (compare_job (a) (b))) ”
  &&  (StructPredJob p a )
  **  (StructPredJob q b )
) \/
(
forall (a: RecordJob) (b: RecordJob)  (PreH1 : ((a.(Job_priority) ) <= (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) >= (b.(Job_priority) ))),
  TT && emp 
|--
  “ ((0 - 0 ) = (compare_job (a) (b))) ”
  &&  emp
).

Definition cmp_job_priority_return_wit_1_split_goal_1 :=
forall (a: RecordJob) (b: RecordJob)  (PreH1 : ((a.(Job_priority) ) <= (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) >= (b.(Job_priority) ))),
  ((0 - 0 ) = (compare_job (a) (b)))
.

Definition cmp_job_priority_return_wit_2 :=
(
forall (a: RecordJob) (b: RecordJob) (p: Z) (q: Z)  (PreH1 : ((a.(Job_priority) ) > (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) >= (b.(Job_priority) ))),
  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
|--
  “ ((0 - 1 ) = (compare_job (a) (b))) ”
  &&  (StructPredJob p a )
  **  (StructPredJob q b )
) \/
(
forall (a: RecordJob) (b: RecordJob)  (PreH1 : ((a.(Job_priority) ) > (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) >= (b.(Job_priority) ))),
  TT && emp 
|--
  “ ((0 - 1 ) = (compare_job (a) (b))) ”
  &&  emp
).

Definition cmp_job_priority_return_wit_2_split_goal_1 :=
forall (a: RecordJob) (b: RecordJob)  (PreH1 : ((a.(Job_priority) ) > (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) >= (b.(Job_priority) ))),
  ((0 - 1 ) = (compare_job (a) (b)))
.

Definition cmp_job_priority_return_wit_3 :=
(
forall (a: RecordJob) (b: RecordJob) (p: Z) (q: Z)  (PreH1 : ((a.(Job_priority) ) <= (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) < (b.(Job_priority) ))),
  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
|--
  “ ((1 - 0 ) = (compare_job (a) (b))) ”
  &&  (StructPredJob p a )
  **  (StructPredJob q b )
) \/
(
forall (a: RecordJob) (b: RecordJob)  (PreH1 : ((a.(Job_priority) ) <= (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) < (b.(Job_priority) ))),
  TT && emp 
|--
  “ ((1 - 0 ) = (compare_job (a) (b))) ”
  &&  emp
).

Definition cmp_job_priority_return_wit_3_split_goal_1 :=
forall (a: RecordJob) (b: RecordJob)  (PreH1 : ((a.(Job_priority) ) <= (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) < (b.(Job_priority) ))),
  ((1 - 0 ) = (compare_job (a) (b)))
.

Definition cmp_job_priority_partial_solve_wit_1 :=
forall (a: RecordJob) (b: RecordJob) (p: Z) (q: Z) ,
  (StructPredJob p a )
  **  (StructPredJob q b )
|--
  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
  **  (StructPredJob q b )
.

Definition cmp_job_priority_partial_solve_wit_2 :=
forall (a: RecordJob) (b: RecordJob) (p: Z) (q: Z) ,
  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
  **  (StructPredJob q b )
|--
  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&(((RE_const (q) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&(((RE_const (p) (FET_struct "Job"))) ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
.

Definition qsort_pure_bytes_entail_job_priority_descending :=
forall (original: (@list RecordJob)) (base: Z) (nmemb: Z) (size: Z) (compar: Z) ,
((  “ (size = 8) ”
  &&  “ (nmemb = ((@Zlength RecordJob) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (compar = ( &( "cmp_job_priority" ) )) ”
  &&  “ (job_layout ) ”
  &&  (StructJobArray.full base nmemb original )
&&
(FnPtrSpec.cmp_job_priority.default)))
|--
EX (A: Type) (repr: ((@list Z) -> (A -> Prop))) (le: (A -> (A -> Prop))) (original_2: (@list A)) (rows: (@list (@list Z))) ,
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A) (original_2))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ ((@Forall2 (@list Z) A) repr rows original_2 ) ”
  &&  (UCharArray2.full base nmemb size rows )
&&
((@qsort_cmp_spec A) (((@qsort_pure_repr A) (repr))) (le) (base) (nmemb) (size) (compar))))
  **
  (  (EX (result_2: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original_2 result_2 ) ”
  &&  “ ((@Sorted A) le result_2 ) ”
  &&  “ ((@Forall2 (@list Z) A) repr sorted_rows result_2 ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows ))
  -*
  (EX (result: (@list RecordJob)) ,
  “ ((@Permutation RecordJob) original result ) ”
  &&  “ ((@Sorted RecordJob) job_le result ) ”
  &&  (StructJobArray.full base nmemb result )))
.

Definition qsort_default_entail_pure_bytes {CEnv : CNotation.CEnv} :=
  @SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.Specs.qsort.qsort_default_entail_pure_bytes CEnv.

Module Type VC_Correct.

Include SimpleC.EE.Applications_human.klibc_qsort.qsort_h_program_spec.Specs.Spec_Correct.

Axiom proof_of_cmp_job_priority_safety_wit_1 : cmp_job_priority_safety_wit_1.
Axiom proof_of_cmp_job_priority_safety_wit_2 : cmp_job_priority_safety_wit_2.
Axiom proof_of_cmp_job_priority_safety_wit_3 : cmp_job_priority_safety_wit_3.
Axiom proof_of_cmp_job_priority_safety_wit_4 : cmp_job_priority_safety_wit_4.
Axiom proof_of_cmp_job_priority_return_wit_1 : cmp_job_priority_return_wit_1.
Axiom proof_of_cmp_job_priority_return_wit_2 : cmp_job_priority_return_wit_2.
Axiom proof_of_cmp_job_priority_return_wit_3 : cmp_job_priority_return_wit_3.
Axiom proof_of_cmp_job_priority_partial_solve_wit_1 : cmp_job_priority_partial_solve_wit_1.
Axiom proof_of_cmp_job_priority_partial_solve_wit_2 : cmp_job_priority_partial_solve_wit_2.
Axiom proof_of_qsort_pure_bytes_entail_job_priority_descending : qsort_pure_bytes_entail_job_priority_descending.

End VC_Correct.
