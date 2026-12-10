From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.klibc_qsort Require Import sort_jobs_def.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_lib.
Require Import SimpleC.EE.Applications_human.klibc_qsort.sort_jobs_lib.
Local Open Scope sac.

Module Specs.
Module cmp_job_priority.
Definition default : naive_C_Rules.Spec ([ * void;  * void], i32)%ctype :=
  fun F =>
ALL (a: RecordJob),
ALL (b: RecordJob),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  ((StructPredJob p a )
  **  (StructPredJob q b )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ (retval = (compare_job (a) (b))) ”
  &&  (StructPredJob p a )
  **  (StructPredJob q b )))
  F.
End cmp_job_priority.
Module qsort.
Definition job_priority_descending : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (original: (@list RecordJob)),
HoareFun ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
((  “ (size = 8) ”
  &&  “ (nmemb = ((@Zlength RecordJob) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (compar = ( &( "cmp_job_priority" ) )) ”
  &&  “ (job_layout ) ”
  &&  (StructJobArray.full base nmemb original )
&&
(func_ptr_spec ( &( "cmp_job_priority" ) ) (fun F_2 =>
ALL (a: RecordJob),
ALL (b: RecordJob),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  ((StructPredJob p a )
  **  (StructPredJob q b )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ (retval = (compare_job (a) (b))) ”
  &&  (StructPredJob p a )
  **  (StructPredJob q b )))
  F_2)))))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (result: (@list RecordJob)) ,
  “ ((@Permutation RecordJob) original result ) ”
  &&  “ ((@Sorted RecordJob) job_le result ) ”
  &&  (StructJobArray.full base nmemb result )))
  F.
Definition default : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (repr: ((@list Z) -> (A -> Assertion))),
ALL (le: (A -> (A -> Prop))),
ALL (original: (@list A)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  (UCharArray2.full base nmemb size rows )
  **  ((@qsort_reprs A) repr original rows )
&&
((@qsort_cmp_spec A) (repr) (le) (base) (nmemb) (size) (compar)))))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (result: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original result ) ”
  &&  “ ((@Sorted A) le result ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows )
  **  ((@qsort_reprs A) repr result sorted_rows )))
  F.
Definition pure_bytes : naive_C_Rules.Spec ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (repr: ((@list Z) -> (A -> Prop))),
ALL (le: (A -> (A -> Prop))),
ALL (original: (@list A)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ ((@Forall2 (@list Z) A) repr rows original ) ”
  &&  (UCharArray2.full base nmemb size rows )
&&
((@qsort_cmp_spec A) (((@qsort_pure_repr A) (repr))) (le) (base) (nmemb) (size) (compar)))))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (result: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original result ) ”
  &&  “ ((@Sorted A) le result ) ”
  &&  “ ((@Forall2 (@list Z) A) repr sorted_rows result ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows )))
  F.
End qsort.
End Specs.

Module FnPtrSpec.
Module cmp_job_priority.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_job_priority" ) ) Specs.cmp_job_priority.default.
End cmp_job_priority.
Module qsort.
Definition job_priority_descending : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.job_priority_descending.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.default.
Definition pure_bytes : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.pure_bytes.
End qsort.
End FnPtrSpec.

(*----- Function cmp_job_priority -----*)

Definition cmp_job_priority_safety_wit_1 :=
forall (a: RecordJob) (b: RecordJob) (p: Z) (q: Z)  (PreH1 : ((a.(Job_priority) ) <= (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) < (b.(Job_priority) ))),
  ((&((q)  # "Job" ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&((q)  # "Job" ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((( &( "right" ) )) # UInt  |-> (b.(Job_priority) ))
  **  ((&((p)  # "Job" ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&((p)  # "Job" ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
  **  ((( &( "left" ) )) # UInt  |-> (a.(Job_priority) ))
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ ((1 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 - 0 )) ”
.

Definition cmp_job_priority_safety_wit_2 :=
forall (a: RecordJob) (b: RecordJob) (p: Z) (q: Z)  (PreH1 : ((a.(Job_priority) ) > (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) >= (b.(Job_priority) ))),
  ((&((q)  # "Job" ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&((q)  # "Job" ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((( &( "right" ) )) # UInt  |-> (b.(Job_priority) ))
  **  ((&((p)  # "Job" ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&((p)  # "Job" ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
  **  ((( &( "left" ) )) # UInt  |-> (a.(Job_priority) ))
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ ((0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 1 )) ”
.

Definition cmp_job_priority_safety_wit_3 :=
forall (a: RecordJob) (b: RecordJob) (p: Z) (q: Z)  (PreH1 : ((a.(Job_priority) ) <= (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) >= (b.(Job_priority) ))),
  ((&((q)  # "Job" ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&((q)  # "Job" ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((( &( "right" ) )) # UInt  |-> (b.(Job_priority) ))
  **  ((&((p)  # "Job" ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&((p)  # "Job" ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
  **  ((( &( "left" ) )) # UInt  |-> (a.(Job_priority) ))
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ ((0 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 0 )) ”
.

Definition cmp_job_priority_safety_wit_4 :=
forall (a: RecordJob) (b: RecordJob) (p: Z) (q: Z)  (PreH1 : ((a.(Job_priority) ) > (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) < (b.(Job_priority) ))),
  ((&((q)  # "Job" ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&((q)  # "Job" ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((( &( "right" ) )) # UInt  |-> (b.(Job_priority) ))
  **  ((&((p)  # "Job" ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&((p)  # "Job" ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
  **  ((( &( "left" ) )) # UInt  |-> (a.(Job_priority) ))
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ False ”
.

Definition cmp_job_priority_return_wit_1 :=
(
forall (a: RecordJob) (b: RecordJob) (p: Z) (q: Z)  (PreH1 : ((a.(Job_priority) ) <= (b.(Job_priority) ))) (PreH2 : ((a.(Job_priority) ) >= (b.(Job_priority) ))),
  ((&((q)  # "Job" ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&((q)  # "Job" ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((&((p)  # "Job" ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&((p)  # "Job" ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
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
  ((&((q)  # "Job" ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&((q)  # "Job" ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((&((p)  # "Job" ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&((p)  # "Job" ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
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
  ((&((q)  # "Job" ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&((q)  # "Job" ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((&((p)  # "Job" ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&((p)  # "Job" ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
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
  ((&((p)  # "Job" ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&((p)  # "Job" ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
  **  (StructPredJob q b )
.

Definition cmp_job_priority_partial_solve_wit_2 :=
forall (a: RecordJob) (b: RecordJob) (p: Z) (q: Z) ,
  ((&((p)  # "Job" ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&((p)  # "Job" ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
  **  (StructPredJob q b )
|--
  ((&((q)  # "Job" ->ₛ "priority")) # UInt  |-> (b.(Job_priority) ))
  **  ((&((q)  # "Job" ->ₛ "id")) # UInt  |-> (b.(Job_id) ))
  **  ((&((p)  # "Job" ->ₛ "priority")) # UInt  |-> (a.(Job_priority) ))
  **  ((&((p)  # "Job" ->ₛ "id")) # UInt  |-> (a.(Job_id) ))
.

(* Shallow FunAssertion specs for qsort. *)
Definition qsort_sig : FuncSig := ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype.

Definition qsort_job_priority_descending : naive_C_Rules.Spec qsort_sig :=
  fun F =>
ALL (original: (@list RecordJob)),
HoareFun ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
((  “ (size = 8) ”
  &&  “ (nmemb = ((@Zlength RecordJob) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ (compar = ( &( "cmp_job_priority" ) )) ”
  &&  “ (job_layout ) ”
  &&  (StructJobArray.full base nmemb original )
&&
(FnPtrSpec.cmp_job_priority.default))))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (result: (@list RecordJob)) ,
  “ ((@Permutation RecordJob) original result ) ”
  &&  “ ((@Sorted RecordJob) job_le result ) ”
  &&  (StructJobArray.full base nmemb result )))
  F.

Definition qsort_default : naive_C_Rules.Spec qsort_sig :=
  fun F =>
ALL A : Type,
ALL (repr: ((@list Z) -> (A -> Assertion))),
ALL (le: (A -> (A -> Prop))),
ALL (original: (@list A)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  (UCharArray2.full base nmemb size rows )
  **  ((@qsort_reprs A) repr original rows )
&&
((@qsort_cmp_spec A) (repr) (le) (base) (nmemb) (size) (compar)))))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (result: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original result ) ”
  &&  “ ((@Sorted A) le result ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows )
  **  ((@qsort_reprs A) repr result sorted_rows )))
  F.

Definition qsort_pure_bytes : naive_C_Rules.Spec qsort_sig :=
  fun F =>
ALL A : Type,
ALL (repr: ((@list Z) -> (A -> Prop))),
ALL (le: (A -> (A -> Prop))),
ALL (original: (@list A)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * void; u64; u64;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ ((@Forall2 (@list Z) A) repr rows original ) ”
  &&  (UCharArray2.full base nmemb size rows )
&&
((@qsort_cmp_spec A) (((@qsort_pure_repr A) (repr))) (le) (base) (nmemb) (size) (compar)))))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (result: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original result ) ”
  &&  “ ((@Sorted A) le result ) ”
  &&  “ ((@Forall2 (@list Z) A) repr sorted_rows result ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows )))
  F.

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

Definition qsort_default_entail_pure_bytes :=
forall (A: Type) (repr: ((@list Z) -> (A -> Prop))) (le: (A -> (A -> Prop))) (original: (@list A)) (rows: (@list (@list Z))) (base: Z) (nmemb: Z) (size: Z) (compar: Z) ,
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A) (original))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A) le ) ”
  &&  “ ((@Forall2 (@list Z) A) repr rows original ) ”
  &&  (UCharArray2.full base nmemb size rows )
&&
((@qsort_cmp_spec A) (((@qsort_pure_repr A) (repr))) (le) (base) (nmemb) (size) (compar))))
|--
EX (A_2: Type) (repr_2: ((@list Z) -> (A_2 -> Assertion))) (le_2: (A_2 -> (A_2 -> Prop))) (original_2: (@list A_2)) (rows_2: (@list (@list Z))) ,
((  “ (0 < size) ”
  &&  “ (nmemb = ((@Zlength A_2) (original_2))) ”
  &&  “ (nmemb <= (UINT64_MAX ÷ 10 )) ”
  &&  “ ((nmemb * size ) <= UINT64_MAX) ”
  &&  “ ((@qsort_total_preorder A_2) le_2 ) ”
  &&  (UCharArray2.full base nmemb size rows_2 )
  **  ((@qsort_reprs A_2) repr_2 original_2 rows_2 )
&&
((@qsort_cmp_spec A_2) (repr_2) (le_2) (base) (nmemb) (size) (compar))))
  **
  (  (EX (result_2: (@list A_2))  (sorted_rows_2: (@list (@list Z))) ,
  “ ((@Permutation A_2) original_2 result_2 ) ”
  &&  “ ((@Sorted A_2) le_2 result_2 ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows_2 )
  **  ((@qsort_reprs A_2) repr_2 result_2 sorted_rows_2 ))
  -*
  (EX (result: (@list A))  (sorted_rows: (@list (@list Z))) ,
  “ ((@Permutation A) original result ) ”
  &&  “ ((@Sorted A) le result ) ”
  &&  “ ((@Forall2 (@list Z) A) repr sorted_rows result ) ”
  &&  (UCharArray2.full base nmemb size sorted_rows )))
.

Module Type VC_Correct.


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
Axiom proof_of_qsort_default_entail_pure_bytes : qsort_default_entail_pure_bytes.

End VC_Correct.
